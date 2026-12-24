// SPDX-License-Identifier: MIT
//! Replays the specification's vectors. `HeapVectors.lean` states their format.

use cada_heap::{AllocError, Class, Config, Heap, Span, StartError};
use cada_tree::Extent;

use super::direct::Direct;
use crate::vectors::{Failure, Vectors};

/// The vectors, made by `build.rs`.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/heap.vectors"));

/// The fewest calls the vectors may hold: fewer means they were cut short.
const FEWEST: usize = 5000;

/// The most roots in a run.
const ROOTS: usize = 8;

/// The most budgets in a run.
const BUDGETS: usize = 8;

/// Words that hold the largest heap in the vectors.
pub(crate) const WORDS: usize = 12_000;

/// The statuses of the core that a replayed call can answer with.
const DONE: u64 = 0;
const BAD_CONFIG: u64 = 1;
const BAD_ALIGN: u64 = 2;
const EXHAUSTED: u64 = 3;
const NOT_LIVE: u64 = 5;
const NO_ROOM: u64 = 7;

/// What to replay against. An error is the status word of a refusal.
pub(crate) trait Subject {
    /// Allocates.
    fn alloc(&mut self, size: u64, align: u64) -> Result<Span, u64>;
    /// Frees the allocation at this offset.
    fn free(&mut self, offset: u64) -> Result<(), u64>;
    /// The usable size of the allocation at this offset.
    fn usable_size(&mut self, offset: u64) -> Result<u64, u64>;
}

impl Subject for Heap<'_> {
    fn alloc(&mut self, size: u64, align: u64) -> Result<Span, u64> {
        Heap::alloc(self, size, align).map_err(|why| match why {
            AllocError::Align => BAD_ALIGN,
            AllocError::Exhausted => EXHAUSTED,
        })
    }

    fn free(&mut self, offset: u64) -> Result<(), u64> {
        Heap::free(self, offset).map_err(|_| NOT_LIVE)
    }

    fn usable_size(&mut self, offset: u64) -> Result<u64, u64> {
        Heap::usable_size(self, offset).ok_or(NOT_LIVE)
    }
}

impl Subject for Direct<'_> {
    fn alloc(&mut self, size: u64, align: u64) -> Result<Span, u64> {
        if !self.grants(align) {
            return Err(BAD_ALIGN);
        }
        let (offset, size) = Direct::alloc(self, size, align).ok_or(EXHAUSTED)?;
        Ok(Span { offset, size })
    }

    fn free(&mut self, offset: u64) -> Result<(), u64> {
        Direct::free(self, offset).then_some(()).ok_or(NOT_LIVE)
    }

    fn usable_size(&mut self, offset: u64) -> Result<u64, u64> {
        Direct::usable_size(self, offset).ok_or(NOT_LIVE)
    }
}

/// A way to make a heap.
pub(crate) trait Maker {
    /// The heap it makes.
    type Heap<'a>: Subject;
    /// Starts one in `memory`. An error is the status word of a refusal.
    fn start<'a>(
        memory: &'a mut [u64],
        config: &Config,
        class: impl Fn(usize) -> Class,
    ) -> Result<Self::Heap<'a>, u64>;
}

/// The core compiled from Lean.
pub(crate) struct Linked;

impl Maker for Linked {
    type Heap<'a> = Heap<'a>;

    fn start<'a>(
        memory: &'a mut [u64],
        config: &Config,
        class: impl Fn(usize) -> Class,
    ) -> Result<Heap<'a>, u64> {
        Heap::start(memory, config, class).map_err(|why| match why {
            StartError::Config => BAD_CONFIG,
            StartError::Budgets => NO_ROOM,
            // No run needs more than the replay has.
            StartError::Memory(_) => u64::MAX,
        })
    }
}

/// The same operations written directly in Rust.
pub(crate) struct Written;

impl Maker for Written {
    type Heap<'a> = Direct<'a>;

    /// The checks of a configuration are the core's business. These do for the runs.
    fn start<'a>(
        memory: &'a mut [u64],
        config: &Config,
        class: impl Fn(usize) -> Class,
    ) -> Result<Direct<'a>, u64> {
        let valid = (1..=512).map(|i| 8 * i).all(|size| {
            let order = class(size).slab_order;
            order >= config.page_order && order < 64 && (1 << order) / size <= 1 << 16
        });
        if !valid {
            return Err(BAD_CONFIG);
        }
        Direct::start(memory, config, class).ok_or(NO_ROOM)
    }
}

/// Replays every run against the heaps `M` makes in `memory`, and returns how
/// many calls agreed.
pub(crate) fn replay<M: Maker>(memory: &mut [u64]) -> Result<usize, Failure> {
    let memory = memory.get_mut(..WORDS).ok_or(Failure::Malformed(0))?;
    let mut vectors = Vectors::new(VECTORS);
    while let Some(page_order) = vectors.first()? {
        let page_order = u32::try_from(page_order).map_err(|_| vectors.malformed())?;
        let align_order = vectors.small()?;
        let mut roots = [Extent {
            offset: 0,
            order: 0,
        }; ROOTS];
        let count = vectors.small()? as usize;
        let roots = roots.get_mut(..count).ok_or(vectors.malformed())?;
        for root in &mut *roots {
            root.offset = vectors.next()?;
            root.order = vectors.small()?;
        }
        let (base, spread) = (vectors.small()?, vectors.small()?);
        let mut budgets = [(0, 0); BUDGETS];
        let count = vectors.small()? as usize;
        let budgets = budgets.get_mut(..count).ok_or(vectors.malformed())?;
        for (class, budget) in &mut *budgets {
            *class = vectors.small()? as usize;
            *budget = vectors.next()?;
        }
        let class = |size: usize| {
            let class = size / 8 - 1;
            Class {
                slab_order: base + class as u32 % spread,
                budget: budgets.iter().find(|b| b.0 == class).map_or(0, |b| b.1),
            }
        };
        let config = Config {
            roots,
            page_order,
            align_order,
        };
        // What the memory held before must not matter.
        memory.fill(0x5555_5555_5555_5555);
        let heap = M::start(memory, &config, class);
        let expected = vectors.next()?;
        vectors.check(heap.as_ref().err().copied().unwrap_or(DONE) == expected)?;
        let Ok(mut heap) = heap else { continue };
        for _ in 0..vectors.next()? {
            let agrees = agrees(&mut heap, &mut vectors)?;
            vectors.check(agrees)?;
        }
    }
    vectors.finish(FEWEST)
}

/// Makes one call and compares its answer with the specification's.
fn agrees<S: Subject>(heap: &mut S, vectors: &mut Vectors) -> Result<bool, Failure> {
    Ok(match vectors.next()? {
        0 => {
            let (size, align) = (vectors.next()?, vectors.next()?);
            let expected = match vectors.next()? {
                DONE => Ok(Span {
                    offset: vectors.next()?,
                    size: vectors.next()?,
                }),
                refusal => Err(refusal),
            };
            heap.alloc(size, align) == expected
        }
        1 => {
            let done = heap.free(vectors.next()?);
            done.err().unwrap_or(DONE) == vectors.next()?
        }
        2 => {
            let offset = vectors.next()?;
            let expected = match vectors.next()? {
                DONE => Ok(vectors.next()?),
                refusal => Err(refusal),
            };
            heap.usable_size(offset) == expected
        }
        _ => return Err(vectors.malformed()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A heap that answers one kind of call wrongly.
    struct Wrong<'a, const CALL: u32>(Heap<'a>);

    impl<const CALL: u32> Subject for Wrong<'_, CALL> {
        fn alloc(&mut self, size: u64, align: u64) -> Result<Span, u64> {
            let mut span = Subject::alloc(&mut self.0, size, align)?;
            span.offset += u64::from(CALL == 0);
            span.size += u64::from(CALL == 1);
            Ok(span)
        }

        fn free(&mut self, offset: u64) -> Result<(), u64> {
            let done = Subject::free(&mut self.0, offset);
            if CALL == 2 {
                Ok(())
            } else {
                done
            }
        }

        fn usable_size(&mut self, offset: u64) -> Result<u64, u64> {
            let size = Subject::usable_size(&mut self.0, offset)?;
            Ok(size + u64::from(CALL == 3))
        }
    }

    struct WrongMaker<const CALL: u32>;

    impl<const CALL: u32> Maker for WrongMaker<CALL> {
        type Heap<'a> = Wrong<'a, CALL>;

        fn start<'a>(
            memory: &'a mut [u64],
            config: &Config,
            class: impl Fn(usize) -> Class,
        ) -> Result<Self::Heap<'a>, u64> {
            // The last one forgets the budgets.
            let class = |size| Class {
                budget: if CALL == 4 { 0 } else { class(size).budget },
                ..class(size)
            };
            Linked::start(memory, config, class).map(Wrong)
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
        ] {
            assert!(matches!(result, Err(Failure::Differs(_))), "{result:?}");
        }
    }

    #[test]
    fn both_heaps_agree_with_the_specification() {
        let mut memory = vec![0; WORDS];
        let linked = replay::<Linked>(&mut memory);
        assert!(linked.is_ok(), "{linked:?}");
        assert_eq!(replay::<Written>(&mut memory), linked);
    }
}
