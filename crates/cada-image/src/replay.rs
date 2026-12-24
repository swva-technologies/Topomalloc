// SPDX-License-Identifier: MIT
//! Replays the specification's vectors. `PoolVectors.lean` states their format.

use cada_pool::{Exhausted, Handle, Pool, Slot};

use crate::direct::Direct;

/// The vectors, made by `build.rs`.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/pool.vectors"));

/// The fewest calls the vectors may hold: fewer means they were cut short.
const FEWEST: usize = 2000;

/// Words that hold the largest pool in the vectors.
pub(crate) const WORDS: usize = 70_000;

/// What to replay against.
pub(crate) trait Subject {
    /// Takes one slot.
    fn take(&mut self) -> Option<u64>;
    /// Takes up to `most` slots, passes on their handles and counts them.
    fn take_many(&mut self, most: u32, give: &mut dyn FnMut(u64)) -> Option<usize>;
    /// The slot a handle names.
    fn resolve(&mut self, handle: u64) -> Option<u64>;
    /// Gives back the slot a handle names.
    fn release(&mut self, handle: u64) -> Option<()>;
}

/// The pool's name for its slots.
pub(crate) struct Replayed;

impl Subject for Pool<'_, Replayed> {
    fn take(&mut self) -> Option<u64> {
        Pool::take(self).ok().map(|slot| slot.handle().to_raw())
    }

    fn take_many(&mut self, most: u32, give: &mut dyn FnMut(u64)) -> Option<usize> {
        let taken: Result<usize, Exhausted> =
            Pool::take_many(self, most, |slot: Slot<Replayed>| {
                give(slot.handle().to_raw())
            });
        taken.ok()
    }

    fn resolve(&mut self, handle: u64) -> Option<u64> {
        Pool::resolve(self, Handle::from_raw(handle))
            .ok()
            .map(u64::from)
    }

    fn release(&mut self, handle: u64) -> Option<()> {
        self.release_handle(Handle::from_raw(handle)).ok()
    }
}

impl Subject for Direct<'_> {
    fn take(&mut self) -> Option<u64> {
        Direct::take(self)
    }

    fn take_many(&mut self, most: u32, give: &mut dyn FnMut(u64)) -> Option<usize> {
        let taken = Direct::take_many(self, most as usize)?;
        self.batch().iter().take(taken).for_each(|&h| give(h));
        Some(taken)
    }

    fn resolve(&mut self, handle: u64) -> Option<u64> {
        Direct::resolve(self, handle).map(|i| i as u64)
    }

    fn release(&mut self, handle: u64) -> Option<()> {
        Direct::release(self, handle)
    }
}

/// Why a replay failed. The number is how many calls had agreed before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    /// The vectors are not in their format, or there are too few.
    Malformed(usize),
    /// A call answered something else than the specification.
    Differs(usize),
}

/// A way to make a pool.
pub(crate) trait Maker {
    /// The pool it makes.
    type Pool<'a>: Subject;
    /// Starts one in `memory`.
    fn start(memory: &mut [u64], capacity: u32, batch: u32) -> Option<Self::Pool<'_>>;
}

/// The core compiled from Lean.
pub(crate) struct Linked;

impl Maker for Linked {
    type Pool<'a> = Pool<'a, Replayed>;

    fn start(memory: &mut [u64], capacity: u32, batch: u32) -> Option<Self::Pool<'_>> {
        Pool::start(memory, capacity, batch).ok()
    }
}

/// The same operations written directly in Rust.
pub(crate) struct Written;

impl Maker for Written {
    type Pool<'a> = Direct<'a>;

    fn start(memory: &mut [u64], capacity: u32, batch: u32) -> Option<Self::Pool<'_>> {
        Some(Direct::start(memory, capacity as usize, batch as usize))
    }
}

/// Replays every run against the pools `M` makes in `memory`, and returns how
/// many calls agreed.
pub(crate) fn replay<M: Maker>(memory: &mut [u64]) -> Result<usize, Failure> {
    let mut numbers = VECTORS.split_ascii_whitespace().map(str::parse::<u64>);
    let mut agreed = 0;
    while let Some(first) = numbers.next() {
        let mut next = || match numbers.next() {
            Some(Ok(n)) => Ok(n),
            _ => Err(Failure::Malformed(agreed)),
        };
        let capacity = first.map_err(|_| Failure::Malformed(agreed))?;
        let (batch, count) = (next()?, next()?);
        // What the memory held before must not matter.
        memory.fill(0x5555_5555_5555_5555);
        let mut pool =
            M::start(memory, narrow(capacity)?, narrow(batch)?).ok_or(Failure::Differs(agreed))?;
        for _ in 0..count {
            let mut next = || match numbers.next() {
                Some(Ok(n)) => Ok(n),
                _ => Err(Failure::Malformed(agreed)),
            };
            if !agrees(&mut pool, &mut next)? {
                return Err(Failure::Differs(agreed));
            }
            agreed += 1;
        }
    }
    if agreed < FEWEST {
        return Err(Failure::Malformed(agreed));
    }
    Ok(agreed)
}

/// A number that must fit 32 bits.
fn narrow(n: u64) -> Result<u32, Failure> {
    u32::try_from(n).map_err(|_| Failure::Malformed(0))
}

/// Makes one call and compares its answer with the specification's.
fn agrees(
    pool: &mut impl Subject,
    next: &mut impl FnMut() -> Result<u64, Failure>,
) -> Result<bool, Failure> {
    let (call, argument, status) = (next()?, next()?, next()?);
    let done = status == 0;
    Ok(match call {
        0 => {
            let expected = if done { Some(next()?) } else { None };
            pool.take() == expected
        }
        1 => {
            let expected = if done { Some(next()?) } else { None };
            let mut same = true;
            let mut failure = None;
            let mut given = 0;
            let taken = pool.take_many(narrow(argument)?, &mut |handle| match next() {
                Ok(n) => {
                    same &= n == handle;
                    given += 1;
                }
                Err(e) => failure = Some(e),
            });
            if let Some(e) = failure {
                return Err(e);
            }
            same && taken.map(|n| n as u64) == expected && given == expected.unwrap_or(0)
        }
        2 => {
            let expected = if done { Some(next()?) } else { None };
            pool.resolve(argument) == expected
        }
        3 => pool.release(argument).is_some() == done,
        _ => return Err(Failure::Malformed(0)),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A pool that answers one kind of call wrongly.
    struct Wrong<'a, const CALL: u32>(Pool<'a, Replayed>);

    impl<const CALL: u32> Subject for Wrong<'_, CALL> {
        fn take(&mut self) -> Option<u64> {
            let handle = Subject::take(&mut self.0);
            handle.map(|h| if CALL == 0 { h ^ (1 << 16) } else { h })
        }

        fn take_many(&mut self, most: u32, give: &mut dyn FnMut(u64)) -> Option<usize> {
            let most = if CALL == 1 { most / 2 } else { most };
            Subject::take_many(&mut self.0, most, give)
        }

        fn resolve(&mut self, handle: u64) -> Option<u64> {
            let slot = Subject::resolve(&mut self.0, handle);
            slot.or((CALL == 2).then_some(0))
        }

        fn release(&mut self, handle: u64) -> Option<()> {
            let done = Subject::release(&mut self.0, handle);
            done.or((CALL == 3).then_some(()))
        }
    }

    struct WrongMaker<const CALL: u32>;

    impl<const CALL: u32> Maker for WrongMaker<CALL> {
        type Pool<'a> = Wrong<'a, CALL>;

        fn start(memory: &mut [u64], capacity: u32, batch: u32) -> Option<Self::Pool<'_>> {
            Linked::start(memory, capacity, batch).map(Wrong)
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
        ] {
            assert!(matches!(result, Err(Failure::Differs(_))), "{result:?}");
        }
    }

    #[test]
    fn both_pools_agree_with_the_specification() {
        let mut memory = vec![0; WORDS];
        let linked = replay::<Linked>(&mut memory);
        assert!(linked.is_ok(), "{linked:?}");
        assert_eq!(replay::<Written>(&mut memory), linked);
    }

    /// The specification is too slow to fill the largest pool; the core is not.
    #[test]
    fn the_largest_pool_fills_in_order_and_empties() {
        let mut memory = vec![0; WORDS];
        let mut pool = Pool::<Replayed>::start(&mut memory, 65_536, 64).unwrap();
        let mut slots = Vec::new();
        while pool.take_many(64, |slot| slots.push(slot)).is_ok() {}
        assert!(slots.iter().map(|s| usize::from(s.index())).eq(0..65_536));
        // Free slots are found again, lowest first, wherever they are.
        for index in [65_535_usize, 4096, 4095, 40_000, 63, 64] {
            let slot = slots.remove(
                slots
                    .iter()
                    .position(|s| usize::from(s.index()) == index)
                    .unwrap(),
            );
            pool.release(slot).unwrap();
        }
        for index in [63, 64, 4095, 4096, 40_000, 65_535] {
            assert_eq!(pool.take().map(|s| s.index()), Ok(index));
        }
        assert_eq!(pool.take().err(), Some(Exhausted));
    }
}
