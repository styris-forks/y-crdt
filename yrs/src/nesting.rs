use crate::block::{Block, Item, ItemContent};
use crate::node::TypePtr;
use crate::update::{BlockSet, Update};
use crate::{Doc, ID};
use smallvec::SmallVec;
use std::collections::HashMap;

/// See [Update::nesting_depth].
pub(crate) fn nesting_depth(update: &Update, doc: &Doc) -> u32 {
    if !is_ordered(&update.blocks) {
        return u32::MAX;
    }

    let mut incoming: SmallVec<[&BlockSet; 2]> = SmallVec::new();
    incoming.push(&update.blocks);
    incoming.extend(doc.pending.as_ref().map(|pending| &pending.update.blocks));

    let mut nesting = Nesting {
        doc,
        incoming: incoming.clone(),
        depths: HashMap::new(),
    };
    let mut deepest = 0;
    for block in incoming
        .iter()
        .flat_map(|set| set.clients.values().flatten())
    {
        if let Block::Item(item) = block
            && is_node(item)
            && doc.blocks.is_missing(&item.id)
        {
            deepest = deepest.max(nesting.parent_depth(item).saturating_add(1));
        }
    }
    deepest
}

/// Checks if blocks of each client are sorted by clock and don't overlap, which [find] relies on.
fn is_ordered(blocks: &BlockSet) -> bool {
    blocks.clients.values().all(|blocks| {
        let mut end = 0;
        blocks.iter().all(|block| {
            let start = u64::from(block.id().clock);
            let in_order = start >= end;
            end = start + u64::from(block.len());
            in_order
        })
    })
}

fn is_node(item: &Item) -> bool {
    matches!(item.content, ItemContent::Node(_))
}

/// Depth of an already integrated `parent`, 0 for a root type.
fn integrated_depth(parent: &TypePtr) -> u32 {
    let mut depth = 0;
    let mut parent = parent.as_node().copied();
    while let Some(item) = parent.and_then(|node| node.item) {
        depth += 1;
        parent = item.parent.as_node().copied();
    }
    depth
}

struct Nesting<'a> {
    doc: &'a Doc,
    /// Blocks of the update, followed by the pending ones.
    incoming: SmallVec<[&'a BlockSet; 2]>,
    /// Parent depths of visited items, `None` while they are being computed.
    depths: HashMap<*const Item, Option<u32>>,
}

impl<'a> Nesting<'a> {
    /// Depth of the parent of a given `item`, 0 for a root type. Uses an explicit stack, as
    /// recursion would overflow on exactly the updates we're looking for.
    fn parent_depth(&mut self, item: &'a Item) -> u32 {
        let mut stack = vec![item];
        while let Some(&item) = stack.last() {
            if let Some(Some(_)) = self.depths.get(&(item as *const Item)) {
                stack.pop();
                continue;
            }
            self.depths.insert(item, None);

            let len = stack.len();
            let mut depth = 0;
            let mut visit = |found: Found<'a>, levels: u32| match found {
                Found::Integrated(found) => depth = depth.max(found + levels),
                Found::Incoming(found) => match self.depths.get(&(found as *const Item)) {
                    None => stack.push(found),
                    // the item is nested inside itself
                    Some(None) => depth = u32::MAX,
                    Some(Some(found)) => depth = depth.max(found.saturating_add(levels)),
                },
            };
            match &item.parent {
                TypePtr::Named(_) => {}
                TypePtr::Node(_) => visit(Found::Integrated(integrated_depth(&item.parent)), 0),
                TypePtr::ID(id) => {
                    for (found, is_node) in find(self.doc, &self.incoming, id) {
                        if is_node {
                            visit(found, 1);
                        }
                    }
                }
                // parent will be taken from one of the neighbors
                TypePtr::Unknown => {
                    for id in item.origin.iter().chain(&item.right_origin) {
                        for (found, _) in find(self.doc, &self.incoming, id) {
                            visit(found, 0);
                        }
                    }
                }
            }
            if stack.len() == len {
                self.depths.insert(item, Some(depth));
                stack.pop();
            }
        }
        self.depths[&(item as *const Item)].unwrap_or(u32::MAX)
    }
}

enum Found<'a> {
    /// Parent depth of an item that's already in the document.
    Integrated(u32),
    Incoming(&'a Item),
}

/// Finds an item with a given `id` and tells if it's a node. The update and the pending blocks may
/// both have one. We don't know which gets integrated, so both are returned.
fn find<'a>(doc: &Doc, incoming: &[&'a BlockSet], id: &ID) -> SmallVec<[(Found<'a>, bool); 2]> {
    if !doc.blocks.is_missing(id) {
        let item = doc.blocks.get_item(id);
        return item
            .map(|item| {
                let depth = integrated_depth(&item.parent);
                (Found::Integrated(depth), is_node(&item))
            })
            .into_iter()
            .collect();
    }
    incoming
        .iter()
        .filter_map(|set| {
            let blocks = set.clients.get(&id.client)?;
            let after = blocks.partition_point(|block| block.id().clock <= id.clock);
            match blocks.get(after.checked_sub(1)?)? {
                Block::Item(item) if id.clock - item.id.clock < item.len => {
                    Some((Found::Incoming(item), is_node(item)))
                }
                _ => None,
            }
        })
        .collect()
}

#[cfg(test)]
mod test {
    use crate::block::{Block, Item, ItemContent};
    use crate::node::{Node, TypePtr, TypeRef};
    use crate::update::Update;
    use crate::{ClientID, Doc, ID};

    const CLIENT: ClientID = ClientID::new(1);

    fn root() -> TypePtr {
        TypePtr::Named("root".into())
    }

    fn nested(clock: u32) -> TypePtr {
        TypePtr::ID(ID::new(CLIENT, clock))
    }

    /// Creates an update with a chain of `len` nodes, each one inside the previous one.
    fn chain(mut parent: TypePtr, clock: u32, len: u32) -> Update {
        let mut update = Update::new();
        for clock in clock..clock + len {
            let id = ID::new(CLIENT, clock);
            let content = ItemContent::Node(Node::new(None, TypeRef::Map));
            let key = Some("key".into());
            let item = Item::new(id, None, None, None, None, parent, key, content).unwrap();
            update.blocks.add_block(Block::Item(item));
            parent = nested(clock);
        }
        update
    }

    #[test]
    fn nesting_depth_of_single_update() {
        let doc = Doc::new();
        let txn = doc.transact();
        assert_eq!(Update::new().nesting_depth(&txn), 0);
        assert_eq!(chain(root(), 0, 1).nesting_depth(&txn), 1);
        assert_eq!(chain(root(), 0, 100_000).nesting_depth(&txn), 100_000);
        assert_eq!(chain(nested(4), 0, 5).nesting_depth(&txn), u32::MAX); // cycle
    }

    #[test]
    fn nesting_depth_includes_integrated_blocks() {
        let mut doc = Doc::new();
        doc.transact_mut()
            .apply_update(chain(root(), 0, 5))
            .unwrap();

        let txn = doc.transact();
        assert_eq!(chain(root(), 0, 5).nesting_depth(&txn), 0); // already known
        assert_eq!(chain(nested(0), 5, 5).nesting_depth(&txn), 6);
        assert_eq!(chain(nested(4), 5, 5).nesting_depth(&txn), 10);
    }

    #[test]
    fn nesting_depth_includes_pending_blocks() {
        let mut doc = Doc::new();
        let update = chain(nested(4), 5, 5);
        doc.transact_mut().apply_update(update).unwrap();

        let txn = doc.transact();
        assert!(txn.has_missing_updates());
        assert_eq!(chain(root(), 0, 5).nesting_depth(&txn), 10);
    }
}
