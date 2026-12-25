// SPDX-License-Identifier: MIT
//! Replays the specification's vectors. `TreeVectors.lean` states their format.

use cada_tree::{Block, BlockTree, Extent, Step, TakeError};

use super::direct::Direct;
use crate::vectors::{Failure, Vectors};

/// The vectors, made by `build.rs`.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/tree.vectors"));

/// The fewest calls the vectors may hold: fewer means they were cut short.
const FEWEST: usize = 6000;

/// The most roots in a run.
const ROOTS: usize = 8;

/// The most blocks a run places at start.
const PLACED: usize = 24;

/// Words that hold the largest tree in the vectors.
pub(crate) const WORDS: usize = 10_000;

/// The statuses of the core that a replayed call can answer with.
const DONE: u64 = 0;
const BAD_ORDER: u64 = 2;
const EXHAUSTED: u64 = 3;
const NOT_FREE: u64 = 4;
const NOT_LIVE: u64 = 5;

/// What to replay against. An error is the status word of a refusal.
pub(crate) trait Subject {
    /// What stands for a block when it is given back.
    type Held;
    /// Stands for these bytes, which must be aligned, whether or not this tree has
    /// handed them out.
    fn hold(extent: Extent) -> Option<Self::Held>;
    /// The next step towards a block.
    fn plan(&mut self, order: u32) -> Result<Step, u64>;
    /// Makes a step.
    fn commit(&mut self, step: Step) -> Result<(), u64>;
    /// Gives a block back.
    fn release(&mut self, block: Self::Held) -> Result<(), u64>;
    /// Takes a block.
    fn take(&mut self, order: u32) -> Result<Extent, u64>;
    /// Whether this many blocks of each order can all be taken.
    fn fits(&self, wanted: &[u64; 64]) -> Result<(), u64>;
    /// How many splits it takes to take this many blocks of each order.
    fn splits(&self, wanted: &[u64; 64]) -> Result<u64, u64>;
    /// How many blocks are divided.
    fn divided(&self) -> u64;
    /// The most that can ever be divided.
    fn most_divided(&self) -> u64;
    /// A merge that can be made.
    fn plan_merge(&mut self) -> Option<Step>;
}

/// The name of the trees.
pub(crate) struct Replayed;

/// The status of a refusal.
fn status(why: TakeError) -> u64 {
    match why {
        TakeError::Order => BAD_ORDER,
        TakeError::Exhausted => EXHAUSTED,
    }
}

impl Subject for BlockTree<'_, Replayed> {
    type Held = Block<Replayed>;

    /// The block comes from another tree of the same name that has nothing else.
    fn hold(extent: Extent) -> Option<Block<Replayed>> {
        let mut memory = [0; 11];
        let mut tree = BlockTree::start(&mut memory, extent.order, &[extent]).ok()?;
        tree.take(extent.order).ok()
    }

    fn plan(&mut self, order: u32) -> Result<Step, u64> {
        BlockTree::plan(self, order).map_err(status)
    }

    fn commit(&mut self, step: Step) -> Result<(), u64> {
        let block = BlockTree::commit(self, step).map_err(|_| NOT_FREE)?;
        // Exactly a take gives a block, and it is the one the step names.
        let expected = match step {
            Step::Take(extent) => Some(extent),
            _ => None,
        };
        if block.map(|b| b.extent()) == expected {
            Ok(())
        } else {
            Err(u64::MAX)
        }
    }

    fn release(&mut self, block: Block<Replayed>) -> Result<(), u64> {
        BlockTree::release(self, block).map_err(|_| NOT_LIVE)
    }

    fn take(&mut self, order: u32) -> Result<Extent, u64> {
        BlockTree::take(self, order)
            .map(|b| b.extent())
            .map_err(status)
    }

    fn fits(&self, wanted: &[u64; 64]) -> Result<(), u64> {
        BlockTree::fits(self, wanted).map_err(status)
    }

    fn splits(&self, wanted: &[u64; 64]) -> Result<u64, u64> {
        BlockTree::splits(self, wanted).map_err(status)
    }

    fn divided(&self) -> u64 {
        BlockTree::divided(self)
    }

    fn most_divided(&self) -> u64 {
        BlockTree::most_divided(self)
    }

    fn plan_merge(&mut self) -> Option<Step> {
        BlockTree::plan_merge(self)
    }
}

/// The tree in Rust and its smallest order, which it does not report itself.
pub(crate) struct Plain<'a>(Direct<'a>, u32);

impl Plain<'_> {
    fn refusal(&self, order: u32) -> u64 {
        if order < self.1 {
            BAD_ORDER
        } else {
            EXHAUSTED
        }
    }

    /// Whether some block that is wanted is below the smallest.
    fn too_small(&self, wanted: &[u64; 64]) -> bool {
        (0..64).zip(wanted).any(|(o, &n)| o < self.1 && n != 0)
    }
}

impl Subject for Plain<'_> {
    type Held = Extent;

    fn hold(extent: Extent) -> Option<Extent> {
        Some(extent)
    }

    fn plan(&mut self, order: u32) -> Result<Step, u64> {
        self.0.plan(order).ok_or(self.refusal(order))
    }

    fn commit(&mut self, step: Step) -> Result<(), u64> {
        self.0.commit(step).then_some(()).ok_or(NOT_FREE)
    }

    fn release(&mut self, block: Extent) -> Result<(), u64> {
        self.0.release(block).then_some(()).ok_or(NOT_LIVE)
    }

    fn take(&mut self, order: u32) -> Result<Extent, u64> {
        self.0.take(order).ok_or(self.refusal(order))
    }

    fn fits(&self, wanted: &[u64; 64]) -> Result<(), u64> {
        if self.too_small(wanted) {
            Err(BAD_ORDER)
        } else {
            self.0.fits(wanted).then_some(()).ok_or(EXHAUSTED)
        }
    }

    fn splits(&self, wanted: &[u64; 64]) -> Result<u64, u64> {
        if self.too_small(wanted) {
            Err(BAD_ORDER)
        } else {
            self.0.splits(wanted).ok_or(EXHAUSTED)
        }
    }

    fn divided(&self) -> u64 {
        self.0.divided()
    }

    fn most_divided(&self) -> u64 {
        self.0.most_divided()
    }

    fn plan_merge(&mut self) -> Option<Step> {
        self.0.plan_merge()
    }
}

/// A way to make a tree.
pub(crate) trait Maker {
    /// The tree it makes.
    type Tree<'a>: Subject;
    /// Starts one in `memory` with a block of each of these orders taken, and writes
    /// where each is.
    fn place<'a>(
        memory: &'a mut [u64],
        smallest: u32,
        roots: &[Extent],
        orders: &[u32],
        offsets: &mut [u64],
    ) -> Option<Self::Tree<'a>>;
}

/// The core compiled from Lean.
pub(crate) struct Linked;

impl Maker for Linked {
    type Tree<'a> = BlockTree<'a, Replayed>;

    fn place<'a>(
        memory: &'a mut [u64],
        smallest: u32,
        roots: &[Extent],
        orders: &[u32],
        offsets: &mut [u64],
    ) -> Option<Self::Tree<'a>> {
        BlockTree::place(memory, smallest, roots, orders, |i, block| {
            // A block of another order gets an offset that no block has.
            let right = orders.get(i) == Some(&block.extent().order);
            if let Some(offset) = offsets.get_mut(i) {
                *offset = if right {
                    block.extent().offset
                } else {
                    u64::MAX
                };
            }
        })
        .ok()
    }
}

/// The same operations written directly in Rust.
pub(crate) struct Written;

impl Maker for Written {
    type Tree<'a> = Plain<'a>;

    fn place<'a>(
        memory: &'a mut [u64],
        smallest: u32,
        roots: &[Extent],
        orders: &[u32],
        offsets: &mut [u64],
    ) -> Option<Self::Tree<'a>> {
        Direct::place(memory, smallest, roots, orders, offsets).map(|tree| Plain(tree, smallest))
    }
}

/// Replays every run against the trees `M` makes in `memory`, and returns how
/// many calls agreed.
pub(crate) fn replay<M: Maker>(memory: &mut [u64]) -> Result<usize, Failure> {
    let memory = memory.get_mut(..WORDS).ok_or(Failure::Malformed(0))?;
    let mut vectors = Vectors::new(VECTORS);
    while let Some(smallest) = vectors.first()? {
        let smallest = u32::try_from(smallest).map_err(|_| vectors.malformed())?;
        let mut roots = [Extent {
            offset: 0,
            order: 0,
        }; ROOTS];
        let count = vectors.small()? as usize;
        let roots = roots.get_mut(..count).ok_or(vectors.malformed())?;
        for root in &mut *roots {
            *root = extent(&mut vectors)?;
        }
        let (mut orders, mut offsets) = ([0; PLACED], [0; PLACED]);
        let count = vectors.small()? as usize;
        let orders = orders.get_mut(..count).ok_or(vectors.malformed())?;
        let offsets = offsets.get_mut(..count).ok_or(vectors.malformed())?;
        for order in &mut *orders {
            *order = vectors.small()?;
        }
        // What the memory held before must not matter.
        memory.fill(0x5555_5555_5555_5555);
        let tree = M::place(memory, smallest, roots, orders, offsets);
        let placed = vectors.next()? == DONE;
        let mut agrees = tree.is_some() == placed;
        if placed {
            for offset in offsets {
                agrees &= vectors.next()? == *offset;
            }
        }
        vectors.check(agrees)?;
        let Some(mut tree) = tree else { continue };
        let calls = vectors.next()?;
        for _ in 0..calls {
            let agrees = self::agrees(&mut tree, &mut vectors)?;
            vectors.check(agrees)?;
        }
    }
    vectors.finish(FEWEST)
}

/// Reads an offset and an order.
fn extent(vectors: &mut Vectors) -> Result<Extent, Failure> {
    Ok(Extent {
        offset: vectors.next()?,
        order: vectors.small()?,
    })
}

/// Reads a list of orders and counts each.
fn wanted(vectors: &mut Vectors) -> Result<[u64; 64], Failure> {
    let mut wanted = [0; 64];
    for _ in 0..vectors.next()? {
        let order = vectors.small()? as usize;
        *wanted.get_mut(order).ok_or(vectors.malformed())? += 1;
    }
    Ok(wanted)
}

/// Makes one call and compares its answer with the specification's.
fn agrees<S: Subject>(tree: &mut S, vectors: &mut Vectors) -> Result<bool, Failure> {
    /// A status, and what follows it when it is 0.
    fn answer<A>(
        vectors: &mut Vectors,
        read: impl FnOnce(&mut Vectors) -> Result<A, Failure>,
    ) -> Result<Result<A, u64>, Failure> {
        match vectors.next()? {
            DONE => read(vectors).map(Ok),
            refusal => Ok(Err(refusal)),
        }
    }
    Ok(match vectors.next()? {
        0 => {
            let order = vectors.small()?;
            let expected = answer(vectors, |v| {
                let number = v.next()?;
                step(number, extent(v)?).ok_or(v.malformed())
            })?;
            tree.plan(order) == expected
        }
        1 => {
            let (number, extent) = (vectors.next()?, extent(vectors)?);
            let done = match step(number, extent) {
                Some(step) => tree.commit(step),
                None if number == 3 => tree.release(S::hold(extent).ok_or(vectors.malformed())?),
                None => return Err(vectors.malformed()),
            };
            done == answer(vectors, |_| Ok(()))?
        }
        2 => {
            let order = vectors.small()?;
            tree.take(order) == answer(vectors, extent)?
        }
        3 => {
            let wanted = wanted(vectors)?;
            tree.fits(&wanted) == answer(vectors, |_| Ok(()))?
        }
        4 => {
            let expected = answer(vectors, extent)?.ok().map(Step::Merge);
            tree.plan_merge() == expected
        }
        5 => {
            let wanted = wanted(vectors)?;
            tree.splits(&wanted) == answer(vectors, Vectors::next)?
        }
        6 => tree.divided() == vectors.next()?,
        7 => tree.most_divided() == vectors.next()?,
        _ => return Err(vectors.malformed()),
    })
}

/// The step with this number, if it is not a release.
fn step(number: u64, extent: Extent) -> Option<Step> {
    match number {
        0 => Some(Step::Take(extent)),
        1 => Some(Step::Split(extent)),
        2 => Some(Step::Merge(extent)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tree that answers one kind of call wrongly.
    struct Wrong<'a, const CALL: u32>(BlockTree<'a, Replayed>);

    impl<const CALL: u32> Subject for Wrong<'_, CALL> {
        type Held = Block<Replayed>;

        fn hold(extent: Extent) -> Option<Block<Replayed>> {
            BlockTree::hold(extent)
        }

        fn plan(&mut self, order: u32) -> Result<Step, u64> {
            match Subject::plan(&mut self.0, order) {
                Ok(Step::Split(b)) if CALL == 0 => Ok(Step::Take(b)),
                answer => answer,
            }
        }

        fn commit(&mut self, step: Step) -> Result<(), u64> {
            let done = Subject::commit(&mut self.0, step);
            if CALL == 1 {
                Ok(())
            } else {
                done
            }
        }

        fn release(&mut self, block: Block<Replayed>) -> Result<(), u64> {
            let done = Subject::release(&mut self.0, block);
            if CALL == 2 {
                Ok(())
            } else {
                done
            }
        }

        fn take(&mut self, order: u32) -> Result<Extent, u64> {
            let mut block = Subject::take(&mut self.0, order)?;
            block.offset ^= u64::from(CALL == 3) << block.order;
            Ok(block)
        }

        fn fits(&self, wanted: &[u64; 64]) -> Result<(), u64> {
            match Subject::fits(&self.0, wanted) {
                Err(EXHAUSTED) if CALL == 5 => Ok(()),
                answer => answer,
            }
        }

        fn plan_merge(&mut self) -> Option<Step> {
            Subject::plan_merge(&mut self.0).filter(|_| CALL != 6)
        }

        fn splits(&self, wanted: &[u64; 64]) -> Result<u64, u64> {
            Subject::splits(&self.0, wanted).map(|n| n + u64::from(CALL == 7 && n > 0))
        }

        fn divided(&self) -> u64 {
            Subject::divided(&self.0) + u64::from(CALL == 8)
        }

        fn most_divided(&self) -> u64 {
            Subject::most_divided(&self.0) + u64::from(CALL == 9)
        }
    }

    struct WrongMaker<const CALL: u32>;

    impl<const CALL: u32> Maker for WrongMaker<CALL> {
        type Tree<'a> = Wrong<'a, CALL>;

        fn place<'a>(
            memory: &'a mut [u64],
            smallest: u32,
            roots: &[Extent],
            orders: &[u32],
            offsets: &mut [u64],
        ) -> Option<Self::Tree<'a>> {
            if CALL == 4 {
                offsets.reverse();
            }
            let tree = Linked::place(memory, smallest, roots, orders, offsets).map(Wrong);
            if CALL == 4 {
                offsets.reverse();
            }
            tree
        }
    }

    #[test]
    fn a_wrong_answer_to_any_call_is_caught() {
        let mut memory = vec![0; WORDS];
        let memory = memory.as_mut_slice();
        for result in [
            replay::<WrongMaker<0>>(memory),
            replay::<WrongMaker<1>>(memory),
            replay::<WrongMaker<2>>(memory),
            replay::<WrongMaker<3>>(memory),
            replay::<WrongMaker<4>>(memory),
            replay::<WrongMaker<5>>(memory),
            replay::<WrongMaker<6>>(memory),
            replay::<WrongMaker<7>>(memory),
            replay::<WrongMaker<8>>(memory),
            replay::<WrongMaker<9>>(memory),
        ] {
            assert!(matches!(result, Err(Failure::Differs(_))), "{result:?}");
        }
    }

    #[test]
    fn both_trees_agree_with_the_specification() {
        let mut memory = vec![0; WORDS];
        let linked = replay::<Linked>(&mut memory);
        assert!(linked.is_ok(), "{linked:?}");
        assert_eq!(replay::<Written>(&mut memory), linked);
    }

    /// The specification is too slow for a tree this large; the core is not.
    #[test]
    fn a_large_tree_fills_in_order_and_becomes_one_block_again() {
        let root = Extent {
            offset: 1 << 30,
            order: 30,
        };
        let words = BlockTree::<Replayed>::words(12, &[root]).unwrap();
        let mut memory = vec![0; words];
        let mut tree = BlockTree::<Replayed>::start(&mut memory, 12, &[root]).unwrap();
        let mut blocks = Vec::new();
        while let Ok(block) = tree.take(12) {
            blocks.push(block);
        }
        assert!(blocks
            .iter()
            .map(|b| b.extent().offset)
            .eq((0..1 << 18).map(|i| (1 << 30) + (i << 12))));
        assert!(blocks.into_iter().all(|b| tree.release(b).is_ok()));
        assert_eq!(tree.take(30).map(|b| b.extent()), Ok(root));
    }
}
