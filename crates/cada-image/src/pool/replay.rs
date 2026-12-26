// SPDX-License-Identifier: MIT
//! Replays the specification's vectors. `PoolVectors.lean` states their format.

use cada_pool::{Exhausted, Generations, Handle, Pool, RunError, Slot, Stale, Ticket, Used};

use super::direct::Direct;
use crate::vectors::{Failure, Vectors};

/// The vectors, made by `build.rs`.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/pool.vectors"));

/// The fewest calls the vectors may hold: fewer means they were cut short.
const FEWEST: usize = 2000;

/// Words that hold the largest pool in the vectors.
pub(crate) const WORDS: usize = 70_000;

/// The most handles that one call gives back in the vectors.
const MOST: usize = 100;

/// The statuses of a run that is refused.
const EXHAUSTED: u64 = 1;
const BAD_RUN: u64 = 3;
/// The status of a search that found a closed slot.
const CLOSED: u64 = 4;

/// What to replay against.
pub(crate) trait Subject {
    /// Takes one slot.
    fn take(&mut self) -> Option<u64>;
    /// Takes up to `most` slots, passes on their handles and counts them.
    fn take_many(&mut self, most: u32, give: &mut dyn FnMut(u64)) -> Option<usize>;
    /// Takes this many consecutive slots, passes on their handles and counts them. An
    /// error is the status word of a refusal.
    fn take_run(&mut self, length: u32, give: &mut dyn FnMut(u64)) -> Result<usize, u64>;
    /// The slot a handle names.
    fn resolve(&mut self, handle: u64) -> Option<u64>;
    /// Gives back the slot a handle names.
    fn release(&mut self, handle: u64) -> Option<()>;
    /// Gives back the slots that several handles name, and counts them.
    fn release_many(&mut self, handles: &[Handle]) -> usize;
    /// Ends a handle and keeps its slot out of use.
    fn close(&mut self, handle: u64) -> Option<()>;
    /// Lets the slot that was closed under this handle be handed out again.
    fn reuse(&mut self, handle: u64) -> Option<()>;
    /// Does with a ticket, a name and a handle, what the call with this number does with the
    /// handle, and says which slot it names if that is the question. An error is a refusal.
    fn present(&mut self, call: u64, name: u64, handle: u64) -> Result<Option<u64>, ()>;
    /// The first slot from this one on that is held or closed: whether it is closed, and
    /// its handle.
    fn next_used(&mut self, from: u32) -> Option<(bool, u64)>;
    /// Gives back every slot.
    fn release_all(&mut self);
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

    fn take_run(&mut self, length: u32, give: &mut dyn FnMut(u64)) -> Result<usize, u64> {
        let mut count = 0;
        Pool::take_run(self, length, |slot: Slot<Replayed>| {
            count += 1;
            give(slot.handle().to_raw());
        })
        .map(|()| count)
        .map_err(|why| match why {
            RunError::Exhausted => EXHAUSTED,
            RunError::Length => BAD_RUN,
        })
    }

    fn resolve(&mut self, handle: u64) -> Option<u64> {
        Pool::resolve(self, Handle::from_raw(handle))
            .ok()
            .map(u64::from)
    }

    fn release(&mut self, handle: u64) -> Option<()> {
        self.release_handle(Handle::from_raw(handle)).ok()
    }

    fn release_many(&mut self, handles: &[Handle]) -> usize {
        self.release_handles(handles)
    }

    fn close(&mut self, handle: u64) -> Option<()> {
        self.close_handle(Handle::from_raw(handle)).ok()
    }

    fn reuse(&mut self, handle: u64) -> Option<()> {
        self.reuse_handle(Handle::from_raw(handle)).ok()
    }

    fn present(&mut self, call: u64, name: u64, handle: u64) -> Result<Option<u64>, ()> {
        let ticket = Ticket::from_words([name, handle]);
        match call {
            2 => self.resolve_ticket(ticket).map(|i| Some(u64::from(i))),
            3 => self.release_ticket(ticket).map(|()| None),
            7 => self.close_ticket(ticket).map(|()| None),
            _ => self.reuse_ticket(ticket).map(|()| None),
        }
        .map_err(|Stale| ())
    }

    fn next_used(&mut self, from: u32) -> Option<(bool, u64)> {
        Pool::next_used(self, from)
            .map(|used| (matches!(used, Used::Closed(_)), used.handle().to_raw()))
    }

    fn release_all(&mut self) {
        Pool::release_all(self);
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

    fn take_run(&mut self, length: u32, give: &mut dyn FnMut(u64)) -> Result<usize, u64> {
        let taken = Direct::take_run(self, length as usize).map_err(|bad| {
            if bad {
                BAD_RUN
            } else {
                EXHAUSTED
            }
        })?;
        self.batch().iter().take(taken).for_each(|&h| give(h));
        Ok(taken)
    }

    fn resolve(&mut self, handle: u64) -> Option<u64> {
        Direct::resolve(self, handle).map(|i| i as u64)
    }

    fn release(&mut self, handle: u64) -> Option<()> {
        Direct::release(self, handle)
    }

    fn release_many(&mut self, handles: &[Handle]) -> usize {
        self.release_handles(handles)
    }

    fn close(&mut self, handle: u64) -> Option<()> {
        Direct::close(self, handle)
    }

    fn reuse(&mut self, handle: u64) -> Option<()> {
        Direct::reuse(self, handle)
    }

    fn present(&mut self, call: u64, name: u64, handle: u64) -> Result<Option<u64>, ()> {
        match call {
            2 => self.resolve_ticket(name, handle).map(|i| Some(i as u64)),
            3 => self.release_ticket(name, handle).map(|()| None),
            7 => self.close_ticket(name, handle).map(|()| None),
            _ => self.reuse_ticket(name, handle).map(|()| None),
        }
        .ok_or(())
    }

    fn next_used(&mut self, from: u32) -> Option<(bool, u64)> {
        Direct::next_used(self, from as usize)
    }

    fn release_all(&mut self) {
        Direct::release_all(self);
    }
}

/// A way to make a pool.
pub(crate) trait Maker {
    /// The pool it makes.
    type Pool<'a>: Subject;
    /// Starts one in `memory` with this first and last generation and this name.
    fn start(
        memory: &mut [u64],
        capacity: u32,
        batch: u32,
        generations: (u64, u64),
        name: u64,
    ) -> Option<Self::Pool<'_>>;
}

/// The core compiled from Lean.
pub(crate) struct Linked;

impl Maker for Linked {
    type Pool<'a> = Pool<'a, Replayed>;

    fn start(
        memory: &mut [u64],
        capacity: u32,
        batch: u32,
        generations: (u64, u64),
        name: u64,
    ) -> Option<Self::Pool<'_>> {
        Pool::start_named(
            memory,
            capacity,
            batch,
            Generations::new(generations.0, generations.1)?,
            name,
        )
        .ok()
    }
}

/// The same operations written directly in Rust.
pub(crate) struct Written;

impl Maker for Written {
    type Pool<'a> = Direct<'a>;

    fn start(
        memory: &mut [u64],
        capacity: u32,
        batch: u32,
        generations: (u64, u64),
        name: u64,
    ) -> Option<Self::Pool<'_>> {
        Some(Direct::start(
            memory,
            capacity as usize,
            batch as usize,
            generations,
            name,
        ))
    }
}

/// Replays every run against the pools `M` makes in `memory`, and returns how
/// many calls agreed.
pub(crate) fn replay<M: Maker>(memory: &mut [u64]) -> Result<usize, Failure> {
    let mut vectors = Vectors::new(VECTORS);
    while let Some(capacity) = vectors.first()? {
        let capacity = u32::try_from(capacity).map_err(|_| vectors.malformed())?;
        let batch = vectors.small()?;
        let generations = (vectors.next()?, vectors.next()?);
        let name = vectors.next()?;
        let count = vectors.next()?;
        // What the memory held before must not matter.
        memory.fill(0x5555_5555_5555_5555);
        let mut pool = M::start(memory, capacity, batch, generations, name)
            .ok_or(Failure::Differs(vectors.agreed))?;
        for _ in 0..count {
            let agrees = agrees(&mut pool, &mut vectors)?;
            vectors.check(agrees)?;
        }
    }
    vectors.finish(FEWEST)
}

/// Makes one call and compares its answer with the specification's.
fn agrees(pool: &mut impl Subject, vectors: &mut Vectors) -> Result<bool, Failure> {
    let (call, argument, status) = (vectors.next()?, vectors.next()?, vectors.next()?);
    let done = status == 0;
    let mut answer = || {
        if done {
            vectors.next().map(Some)
        } else {
            Ok(None)
        }
    };
    Ok(match call {
        0 => pool.take() == answer()?,
        1 | 5 => {
            let expected = answer()?;
            let most = u32::try_from(argument).map_err(|_| vectors.malformed())?;
            let mut same = true;
            let mut failure = None;
            let mut given = 0;
            let mut give = |handle| {
                // More than were expected are not in the vectors.
                given += 1;
                if given <= expected.unwrap_or(0) {
                    match vectors.next() {
                        Ok(n) => same &= n == handle,
                        Err(e) => failure = Some(e),
                    }
                }
            };
            let taken = if call == 1 {
                pool.take_many(most, &mut give)
            } else {
                let taken = pool.take_run(most, &mut give);
                same &= taken.err().unwrap_or(0) == status;
                taken.ok()
            };
            if let Some(e) = failure {
                return Err(e);
            }
            same && taken.map(|n| n as u64) == expected && given == expected.unwrap_or(0)
        }
        2 => pool.resolve(argument) == answer()?,
        3 => pool.release(argument).is_some() == done,
        4 => {
            pool.release_all();
            done
        }
        6 => {
            let expected = answer()?;
            let mut handles = [Handle::from_raw(0); MOST];
            let count = usize::try_from(argument).map_err(|_| vectors.malformed())?;
            let handles = handles
                .get_mut(..count)
                .ok_or_else(|| vectors.malformed())?;
            for handle in handles.iter_mut() {
                *handle = Handle::from_raw(vectors.next()?);
            }
            Some(pool.release_many(handles) as u64) == expected
        }
        7 => pool.close(argument).is_some() == done,
        8 => pool.reuse(argument).is_some() == done,
        10..=13 => {
            let expected = if done && call == 10 {
                Some(vectors.next()?)
            } else {
                None
            };
            let call = [2, 3, 7, 8]
                .get(call as usize - 10)
                .ok_or_else(|| vectors.malformed())?;
            let answer = pool.present(*call, vectors.next()?, argument);
            answer == if done { Ok(expected) } else { Err(()) }
        }
        9 => {
            let from = u32::try_from(argument).map_err(|_| vectors.malformed())?;
            let expected = match status {
                0 | CLOSED => Some((status == CLOSED, vectors.next()?)),
                _ => None,
            };
            pool.next_used(from) == expected
        }
        _ => return Err(vectors.malformed()),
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

        fn take_run(&mut self, length: u32, give: &mut dyn FnMut(u64)) -> Result<usize, u64> {
            let taken = Subject::take_run(&mut self.0, length, give);
            taken.map_err(|why| if CALL == 6 { EXHAUSTED } else { why })
        }

        fn resolve(&mut self, handle: u64) -> Option<u64> {
            let slot = Subject::resolve(&mut self.0, handle);
            slot.or((CALL == 2).then_some(0))
        }

        fn release(&mut self, handle: u64) -> Option<()> {
            let done = Subject::release(&mut self.0, handle);
            done.or((CALL == 3).then_some(()))
        }

        fn release_many(&mut self, handles: &[Handle]) -> usize {
            let count = Subject::release_many(&mut self.0, handles);
            count + usize::from(CALL == 7)
        }

        fn close(&mut self, handle: u64) -> Option<()> {
            if CALL == 8 {
                Subject::release(&mut self.0, handle)
            } else {
                Subject::close(&mut self.0, handle)
            }
        }

        fn reuse(&mut self, handle: u64) -> Option<()> {
            let done = Subject::reuse(&mut self.0, handle);
            done.or((CALL == 9).then_some(()))
        }

        fn present(&mut self, call: u64, name: u64, handle: u64) -> Result<Option<u64>, ()> {
            // A pool that does not look at the name.
            let ticket = if u64::from(CALL) == 20 + call {
                self.0.name()
            } else {
                name
            };
            Subject::present(&mut self.0, call, ticket, handle)
        }

        fn next_used(&mut self, from: u32) -> Option<(bool, u64)> {
            let used = Subject::next_used(&mut self.0, from);
            used.map(|(closed, handle)| (closed && CALL != 10, handle))
        }

        fn release_all(&mut self) {
            if CALL != 4 {
                Subject::release_all(&mut self.0);
            }
        }
    }

    struct WrongMaker<const CALL: u32>;

    impl<const CALL: u32> Maker for WrongMaker<CALL> {
        type Pool<'a> = Wrong<'a, CALL>;

        fn start(
            memory: &mut [u64],
            capacity: u32,
            batch: u32,
            generations: (u64, u64),
            name: u64,
        ) -> Option<Self::Pool<'_>> {
            // The pools whose range is ignored, but for its first, never retire a slot.
            let last = if CALL == 5 {
                (1 << 48) - 1
            } else {
                generations.1
            };
            Linked::start(memory, capacity, batch, (generations.0, last), name).map(Wrong)
        }
    }

    #[test]
    fn a_wrong_answer_to_any_call_is_caught() {
        let mut memory = vec![0; WORDS];
        let memory = memory.as_mut_slice();
        for (i, result) in [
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
            replay::<WrongMaker<10>>(memory),
            replay::<WrongMaker<22>>(memory),
            replay::<WrongMaker<23>>(memory),
            replay::<WrongMaker<27>>(memory),
            replay::<WrongMaker<28>>(memory),
        ]
        .into_iter()
        .enumerate()
        {
            assert!(matches!(result, Err(Failure::Differs(_))), "{i} {result:?}");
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
