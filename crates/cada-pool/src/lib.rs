// SPDX-License-Identifier: MIT
//! A fixed number of slots in memory the caller supplies, with checked handles.
//!
//! The pool is Lean code (`Cada.Core.Pool`), compiled and linked by `build.rs`.
//! `Cada.Refinement.Pool` proves that every call does what `Cada.Spec.Pool` says:
//! a live slot is never handed out twice, a stale handle is always refused, and
//! `take` refuses only when no slot is free. This crate decides nothing. It passes
//! words to the core and gives its answers types.
//!
//! A pool knows slot numbers, not what is stored in a slot. The caller keeps an
//! array beside it and uses [`Slot::index`].
//!
//! ```
//! use cada_pool::Pool;
//!
//! struct Requests; // names this pool, so no other pool's slots fit it
//!
//! let mut memory = [0; 100];
//! assert!(Pool::<Requests>::words(64, 8).is_some_and(|n| n <= memory.len()));
//! let mut pool = Pool::<Requests>::start(&mut memory, 64, 8).unwrap();
//!
//! let slot = pool.take().unwrap();
//! let handle = slot.handle(); // a number, which may leave the process
//! assert_eq!(pool.resolve(handle), Ok(slot.index()));
//! pool.release(slot).unwrap();
//! assert!(pool.resolve(handle).is_err()); // stale, and stale for ever
//! ```
//!
//! A pool that loses its memory, as when its process restarts, must still refuse the
//! handles it issued before. Start it with [`Pool::start_in`] and a range of
//! [`Generations`] that no earlier life used:
//!
//! ```
//! # use cada_pool::{Generations, Pool};
//! // Every life gets 2^32 generations. Whoever starts the process counts the lives.
//! let life = |n: u64| Generations::new(n << 32, (n << 32) + 0xffff_ffff).unwrap();
//!
//! let mut memory = [0; 100];
//! let mut pool = Pool::<()>::start_in(&mut memory, 64, 8, life(0)).unwrap();
//! let handle = pool.take().unwrap().handle();
//!
//! let mut memory = [0; 100]; // nothing is left of the first
//! let mut pool = Pool::<()>::start_in(&mut memory, 64, 8, life(1)).unwrap();
//! let slot = pool.take().unwrap();
//! assert!(pool.resolve(handle).is_err());
//! assert_eq!(pool.resolve(slot.handle()), Ok(0));
//! ```
//!
//! A program with several pools can also give each a name, and send a [`Ticket`] instead of
//! a handle. The core compares the name before it looks at the handle, so another pool's
//! ticket is refused, and so is one from before a restart if the new pool has a new name.
//! That is proved for the compiled code (`Cada.Core.Pool.other_name_stale`). That no two
//! pools have the same name is for the program to see to:
//!
//! ```
//! # use cada_pool::{Generations, Pool, Ticket};
//! const WORDS: usize = Pool::<()>::words(64, 8).unwrap(); // sizes are constants
//! let (mut m, mut n) = ([0; WORDS], [0; WORDS]);
//! let mut a = Pool::<()>::start_named(&mut m, 64, 8, Generations::ALL, 1).unwrap();
//! let mut b = Pool::<()>::start_named(&mut n, 64, 8, Generations::ALL, 2).unwrap();
//!
//! let (slot, other) = (a.take().unwrap(), b.take().unwrap());
//! let sent = a.ticket(&slot).to_words(); // two numbers, which may leave the process
//! assert_eq!(slot.handle(), other.handle()); // a handle does not say which pool
//! assert_eq!(a.resolve_ticket(Ticket::from_words(sent)), Ok(slot.index()));
//! assert!(b.resolve_ticket(Ticket::from_words(sent)).is_err());
//! ```
//!
//! Something outside the program may still use a slot after its holder is done, such as a
//! device that writes to the buffer of that slot. Then give the slot back in two steps.
//! [`Pool::close`] ends its handle at once and keeps the slot out of use. [`Pool::reuse`]
//! lets it be taken again, when nothing uses it any more:
//!
//! ```
//! # use cada_pool::Pool;
//! # let mut memory = [0; 100];
//! # let mut pool = Pool::<()>::start(&mut memory, 64, 8).unwrap();
//! let slot = pool.take().unwrap();
//! let handle = slot.handle();
//! let closed = pool.close(slot).unwrap();
//! assert!(pool.resolve(handle).is_err());
//! assert_eq!(pool.take().unwrap().index(), 1); // slot 0 waits
//!
//! pool.reuse(closed).unwrap(); // the device says that it is done
//! assert_eq!(pool.take().unwrap().index(), 0);
//! ```
//!
//! A slot is given back by value, so giving it back twice does not compile:
//!
//! ```compile_fail,E0382
//! # use cada_pool::Pool;
//! # let mut memory = [0; 100];
//! # let mut pool = Pool::<()>::start(&mut memory, 64, 8).unwrap();
//! let slot = pool.take().unwrap();
//! let _ = pool.release(slot);
//! let _ = pool.release(slot);
//! ```
//!
//! Neither does giving it to a pool with another name:
//!
//! ```compile_fail,E0308
//! # use cada_pool::Pool;
//! # struct A;
//! # struct B;
//! # let (mut m, mut n) = ([0; 100], [0; 100]);
//! # let mut a = Pool::<A>::start(&mut m, 64, 8).unwrap();
//! # let mut b = Pool::<B>::start(&mut n, 64, 8).unwrap();
//! let slot = a.take().unwrap();
//! let _ = b.release(slot);
//! ```

#![no_std]
#![deny(missing_docs)]

use core::fmt;
use core::marker::PhantomData;

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The status word of a call that did what was asked.
const DONE: u64 = 0;
/// The status of a run of a length that cannot be.
const BAD_RUN: u64 = 3;
/// The status of a search that found a closed slot.
const CLOSED: u64 = 4;

/// The most slots a pool can have.
const MOST_SLOTS: u32 = 1 << 16;
/// The words before the slots': the answer, what is fixed at start, and the index's summary.
const HEAD: usize = 22;
/// The word that holds the pool's name.
const NAME: usize = 4;

/// The name of a slot as it may leave the process: 16 bits of index below 48
/// bits of generation. Any number is a handle; only the pool can say whether it
/// names a slot that is held.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Handle(u64);

impl Handle {
    /// Reads a word that came from outside.
    #[must_use]
    pub const fn from_raw(raw: u64) -> Self {
        Self(raw)
    }

    /// The word to send.
    #[must_use]
    pub const fn to_raw(self) -> u64 {
        self.0
    }

    /// The slot it names, if it names one.
    const fn index(self) -> u16 {
        let [low, high, ..] = self.0.to_le_bytes();
        u16::from_le_bytes([low, high])
    }
}

/// A handle under the name of its pool, for a program with more than one. Any two numbers
/// are a ticket; only a pool can say whether they name a slot that it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ticket {
    name: u64,
    handle: Handle,
}

impl Ticket {
    /// Reads two words that came from outside: the pool's name, then the handle.
    #[must_use]
    pub const fn from_words([name, handle]: [u64; 2]) -> Self {
        Self {
            name,
            handle: Handle(handle),
        }
    }

    /// The words to send.
    #[must_use]
    pub const fn to_words(self) -> [u64; 2] {
        [self.name, self.handle.0]
    }

    /// The name of the pool that it says it is from.
    #[must_use]
    pub const fn name(self) -> u64 {
        self.name
    }

    /// The handle.
    #[must_use]
    pub const fn handle(self) -> Handle {
        self.handle
    }
}

/// A slot of the pool named `T`, held by whoever has this value. It is not
/// `Copy` or `Clone`, so it has one holder.
///
/// A slot that is dropped stays taken: give it back with [`Pool::release`].
#[must_use = "a slot that is dropped stays taken"]
pub struct Slot<T> {
    handle: Handle,
    pool: PhantomData<fn() -> T>,
}

impl<T> Slot<T> {
    fn new(raw: u64) -> Self {
        Self {
            handle: Handle(raw),
            pool: PhantomData,
        }
    }

    /// Which slot, from 0.
    #[must_use]
    pub const fn index(&self) -> u16 {
        self.handle.index()
    }

    /// Its name for use outside the process.
    ///
    /// Whoever sends this name back can end the slot's life through
    /// [`Pool::release_handle`]. After that, [`Pool::release`] refuses the slot.
    #[must_use]
    pub const fn handle(&self) -> Handle {
        self.handle
    }
}

impl<T> fmt::Debug for Slot<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Slot").field(&self.handle).finish()
    }
}

/// A slot of the pool named `T` that was closed: its handle is refused, and it is not
/// handed out before [`Pool::reuse`] is given this value.
///
/// If this is dropped, the slot stays out of use. [`Pool::next_used`] finds it again.
#[must_use = "a closed slot is not handed out before `reuse`"]
pub struct Closed<T> {
    handle: Handle,
    pool: PhantomData<fn() -> T>,
}

impl<T> Closed<T> {
    /// Which slot, from 0.
    #[must_use]
    pub const fn index(&self) -> u16 {
        self.handle.index()
    }

    /// The handle it was closed under, which [`Pool::reuse_handle`] takes.
    #[must_use]
    pub const fn handle(&self) -> Handle {
        self.handle
    }
}

impl<T> fmt::Debug for Closed<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Closed").field(&self.handle).finish()
    }
}

/// A slot that is out, as [`Pool::next_used`] finds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Used {
    /// Held under this handle.
    Held(Handle),
    /// Closed under this handle, and waiting for [`Pool::reuse_handle`].
    Closed(Handle),
}

impl Used {
    /// The handle, whichever it is.
    #[must_use]
    pub const fn handle(self) -> Handle {
        match self {
            Self::Held(handle) | Self::Closed(handle) => handle,
        }
    }

    /// Which slot, from 0.
    #[must_use]
    pub const fn index(self) -> u16 {
        self.handle().index()
    }
}

/// Every slot is held, closed or retired.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exhausted;

/// Why there is no run of slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunError {
    /// A run has 1 slot up to 64, and at most the pool's batch limit.
    Length,
    /// No group of 64 slots has so many free side by side.
    Exhausted,
}

/// The handle does not name a slot that is held now, or for [`Pool::reuse_handle`] one that
/// is closed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stale;

/// Why a pool did not start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StartError {
    /// A pool has 1 to 65,536 slots, and a batch is 1 slot up to all of them.
    Shape,
    /// The memory is smaller than this many words.
    Memory(usize),
}

/// The generations a pool may use, from the first to the last: a part of the `2^48` that
/// a [`Handle`] can name.
///
/// A slot's holders get one each, in turn, and the slot retires after the last. Two pools
/// whose ranges do not meet refuse each other's handles, for ever.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Generations {
    first: u64,
    last: u64,
}

impl Generations {
    /// All that there are.
    pub const ALL: Self = Self {
        first: 0,
        last: (1 << 48) - 1,
    };

    /// Those from `first` to `last`, both included. `None` if there are none, or if `last`
    /// does not fit in 48 bits.
    #[must_use]
    pub const fn new(first: u64, last: u64) -> Option<Self> {
        if first <= last && last <= Self::ALL.last {
            Some(Self { first, last })
        } else {
            None
        }
    }
}

/// A pool of slots. `T` names it, so that a slot of one pool cannot be given to
/// another; give each pool a type of its own.
pub struct Pool<'a, T> {
    /// What the core left behind: always a well-formed pool.
    memory: &'a mut [u64],
    /// Where the core writes the handles of a batch.
    batch_at: usize,
    name: PhantomData<fn() -> T>,
}

impl<'a, T> Pool<'a, T> {
    /// How many words of memory a pool of `capacity` slots needs, when a call to
    /// [`take_many`](Self::take_many) may take up to `batch` slots. `None` if there
    /// can be no such pool.
    ///
    /// This is a constant, so that it can be the length of an array. The core works the
    /// number out for itself, with a proof, and a start relies only on that.
    #[must_use]
    pub const fn words(capacity: u32, batch: u32) -> Option<usize> {
        if capacity > MOST_SLOTS || batch == 0 || batch > capacity {
            return None;
        }
        let slots = capacity as usize;
        Some(HEAD + slots + slots.div_ceil(64) + batch as usize)
    }

    /// The same number from the core.
    fn proved_words(capacity: u32, batch: u32) -> Option<usize> {
        // SAFETY: the call takes and returns words and touches no memory.
        let words = unsafe { linked::cada_pool_words(capacity.into(), batch.into()) };
        usize::try_from(words).ok().filter(|&n| n != 0)
    }

    /// Starts a pool with every slot free. What the memory held does not matter.
    ///
    /// A handle from a pool that had these slots before can match a slot of this one,
    /// because generations start again from 0. To empty a pool whose handles may still be
    /// out there, keep it and call [`release_all`](Self::release_all). If its memory is
    /// lost, use [`start_in`](Self::start_in).
    pub fn start(memory: &'a mut [u64], capacity: u32, batch: u32) -> Result<Self, StartError> {
        Self::start_in(memory, capacity, batch, Generations::ALL)
    }

    /// Starts a pool, as [`start`](Self::start) does, that uses only these generations. It
    /// refuses for ever each handle with another one, whoever issued it.
    ///
    /// A slot is out of service after as many releases as there are generations in the
    /// range, so leave room: `2^32` last over an hour if one slot is released a million
    /// times a second.
    pub fn start_in(
        memory: &'a mut [u64],
        capacity: u32,
        batch: u32,
        generations: Generations,
    ) -> Result<Self, StartError> {
        Self::start_named(memory, capacity, batch, generations, 0)
    }

    /// Starts a pool, as [`start_in`](Self::start_in) does, and gives it a name, which it
    /// keeps. It refuses for ever each [`Ticket`] with another name.
    ///
    /// A pool cannot know the names of others. So give each pool of a program a name that no
    /// other pool has or had, also before a restart. The other ways to start name it 0.
    pub fn start_named(
        memory: &'a mut [u64],
        capacity: u32,
        batch: u32,
        generations: Generations,
        name: u64,
    ) -> Result<Self, StartError> {
        let words = Self::proved_words(capacity, batch).ok_or(StartError::Shape)?;
        let memory = memory.get_mut(..words).ok_or(StartError::Memory(words))?;
        // The last `batch` words hold a batch; `words` is more than `batch`.
        let batch_at = usize::try_from(batch).map_or(0, |b| words.saturating_sub(b));
        // SAFETY: `memory` is ours alone for `'a` and is exactly as long as
        // `cada_pool_words` said, which was not 0. `Generations` holds a first that is at
        // most its last, and a last below 2^48. That is all `Storage` asks.
        unsafe {
            linked::cada_pool_start(
                capacity.into(),
                batch.into(),
                generations.first,
                generations.last,
                name,
                memory.as_mut_ptr(),
            );
        }
        Ok(Self {
            memory,
            batch_at,
            name: PhantomData,
        })
    }

    /// Takes the free slot with the lowest index.
    #[inline]
    pub fn take(&mut self) -> Result<Slot<T>, Exhausted> {
        // SAFETY: `memory` holds a well-formed pool: `start` made one, every call
        // of the core leaves one (`Cada.Core.Pool.Pool.wf`), and nothing else
        // writes to it. It is borrowed mutably for the call.
        unsafe { linked::cada_pool_take(self.memory.as_mut_ptr()) };
        if self.word(0) == DONE {
            Ok(Slot::new(self.word(1)))
        } else {
            Err(Exhausted)
        }
    }

    /// Takes up to `most` slots in one call, lowest first, passes each to `give`,
    /// and returns how many there were. One call takes at most the batch limit the
    /// pool started with. It refuses only when `most` is not 0 and none is free.
    pub fn take_many(&mut self, most: u32, give: impl FnMut(Slot<T>)) -> Result<usize, Exhausted> {
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_take_many(self.memory.as_mut_ptr(), most.into()) };
        if self.word(0) != DONE {
            return Err(Exhausted);
        }
        Ok(self.give_batch(give))
    }

    /// Takes `length` slots with consecutive indices, all or none, and passes each to
    /// `give`, lowest first.
    ///
    /// This is for slots that something else fills in one step, as a kernel call does that
    /// writes a range. The slots are taken from one group of 64: indices 0 to 63, 64 to
    /// 127, and so on. A run that would cross from one group to the next is not found. Each
    /// slot is given back by itself.
    ///
    /// Slots taken one at a time come from the lowest free ones and can leave gaps that are
    /// too short, so a pool that must always have a run needs slots to spare or a pool of its
    /// own.
    ///
    /// This passes over all the groups, so it is not for a hot path.
    ///
    /// ```
    /// # use cada_pool::Pool;
    /// # let mut memory = [0; 200];
    /// # let mut pool = Pool::<()>::start(&mut memory, 128, 8).unwrap();
    /// let single = pool.take().unwrap();
    /// let mut first = None;
    /// pool.take_run(4, |slot| {
    ///     first.get_or_insert(slot.index());
    /// })
    /// .unwrap();
    /// assert_eq!((single.index(), first), (0, Some(1)));
    /// ```
    pub fn take_run(&mut self, length: u32, give: impl FnMut(Slot<T>)) -> Result<(), RunError> {
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_take_run(self.memory.as_mut_ptr(), length.into()) };
        match self.word(0) {
            DONE => {
                self.give_batch(give);
                Ok(())
            }
            BAD_RUN => Err(RunError::Length),
            _ => Err(RunError::Exhausted),
        }
    }

    /// Passes on the slots of the last batch and counts them.
    fn give_batch(&self, mut give: impl FnMut(Slot<T>)) -> usize {
        let taken = usize::try_from(self.word(1)).unwrap_or(usize::MAX);
        let batch = self.memory.get(self.batch_at..).unwrap_or(&[]);
        for &raw in batch.iter().take(taken) {
            give(Slot::new(raw));
        }
        taken
    }

    /// Gives a slot back. This is refused only if the slot's life already ended
    /// through its handle.
    #[inline]
    pub fn release(&mut self, slot: Slot<T>) -> Result<(), Stale> {
        self.release_handle(slot.handle)
    }

    /// The slot a handle names, if it is held under that handle now.
    #[inline]
    pub fn resolve(&mut self, handle: Handle) -> Result<u16, Stale> {
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_resolve(self.memory.as_mut_ptr(), handle.0) };
        if self.word(0) == DONE {
            Ok(handle.index())
        } else {
            Err(Stale)
        }
    }

    /// Gives back the slot a handle names, if it is held under that handle now.
    #[inline]
    pub fn release_handle(&mut self, handle: Handle) -> Result<(), Stale> {
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_release_handle(self.memory.as_mut_ptr(), handle.0) };
        if self.word(0) == DONE {
            Ok(())
        } else {
            Err(Stale)
        }
    }

    /// Ends a slot's life and keeps the slot out of use until [`reuse`](Self::reuse). Its
    /// handle is refused from now on, as after [`release`](Self::release). This is refused
    /// only if the slot's life already ended through its handle.
    #[inline]
    pub fn close(&mut self, slot: Slot<T>) -> Result<Closed<T>, Stale> {
        self.close_handle(slot.handle)?;
        Ok(Closed {
            handle: slot.handle,
            pool: PhantomData,
        })
    }

    /// Closes the slot a handle names, if it is held under that handle now. Give the same
    /// handle to [`reuse_handle`](Self::reuse_handle) later.
    #[inline]
    pub fn close_handle(&mut self, handle: Handle) -> Result<(), Stale> {
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_close(self.memory.as_mut_ptr(), handle.0) };
        if self.word(0) == DONE {
            Ok(())
        } else {
            Err(Stale)
        }
    }

    /// Lets a closed slot be taken again. This is refused only if that was already done
    /// through its handle.
    #[inline]
    pub fn reuse(&mut self, closed: Closed<T>) -> Result<(), Stale> {
        self.reuse_handle(closed.handle)
    }

    /// Lets the slot that was closed under this handle be taken again.
    ///
    /// The pool cannot know whether something outside still uses the slot. So decide that
    /// in the program, and never pass on a handle here because a client sent it.
    #[inline]
    pub fn reuse_handle(&mut self, handle: Handle) -> Result<(), Stale> {
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_reuse(self.memory.as_mut_ptr(), handle.0) };
        if self.word(0) == DONE {
            Ok(())
        } else {
            Err(Stale)
        }
    }

    /// The pool's name.
    #[inline]
    #[must_use]
    pub fn name(&self) -> u64 {
        self.word(NAME)
    }

    /// The ticket of a slot of this pool.
    #[inline]
    #[must_use]
    pub fn ticket(&self, slot: &Slot<T>) -> Ticket {
        Ticket {
            name: self.name(),
            handle: slot.handle,
        }
    }

    /// The slot a ticket names, if it has this pool's name and the slot is held under its
    /// handle now.
    #[inline]
    pub fn resolve_ticket(&mut self, ticket: Ticket) -> Result<u16, Stale> {
        let Ticket { name, handle } = ticket;
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_resolve_ticket(self.memory.as_mut_ptr(), name, handle.0) };
        if self.word(0) == DONE {
            Ok(handle.index())
        } else {
            Err(Stale)
        }
    }

    /// Gives back the slot a ticket names, if it has this pool's name and the slot is held
    /// under its handle now.
    #[inline]
    pub fn release_ticket(&mut self, ticket: Ticket) -> Result<(), Stale> {
        let Ticket { name, handle } = ticket;
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_release_ticket(self.memory.as_mut_ptr(), name, handle.0) };
        if self.word(0) == DONE {
            Ok(())
        } else {
            Err(Stale)
        }
    }

    /// Closes the slot a ticket names, as [`close_handle`](Self::close_handle) does, if it has
    /// this pool's name.
    #[inline]
    pub fn close_ticket(&mut self, ticket: Ticket) -> Result<(), Stale> {
        let Ticket { name, handle } = ticket;
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_close_ticket(self.memory.as_mut_ptr(), name, handle.0) };
        if self.word(0) == DONE {
            Ok(())
        } else {
            Err(Stale)
        }
    }

    /// Lets the slot that was closed under this ticket be taken again, if it has this pool's
    /// name. As with [`reuse_handle`](Self::reuse_handle), a ticket that a client sent is no
    /// reason to call this.
    #[inline]
    pub fn reuse_ticket(&mut self, ticket: Ticket) -> Result<(), Stale> {
        let Ticket { name, handle } = ticket;
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_reuse_ticket(self.memory.as_mut_ptr(), name, handle.0) };
        if self.word(0) == DONE {
            Ok(())
        } else {
            Err(Stale)
        }
    }

    /// Finds the first slot from index `from` on that is held or closed. `None` if there is
    /// none.
    ///
    /// With this a program finds every slot that is out, also those that were dropped. To
    /// give all of them back in two steps when a client goes away, close each held one:
    ///
    /// ```
    /// # use cada_pool::{Pool, Used};
    /// # let mut memory = [0; 100];
    /// # let mut pool = Pool::<()>::start(&mut memory, 64, 8).unwrap();
    /// for _ in 0..3 {
    ///     let _ = pool.take().unwrap(); // dropped, so it stays taken
    /// }
    /// let mut from = 0;
    /// let mut closed = 0;
    /// while let Some(used) = pool.next_used(from) {
    ///     if let Used::Held(handle) = used {
    ///         pool.close_handle(handle).unwrap();
    ///         closed += 1;
    ///     }
    ///     from = u32::from(used.index()) + 1;
    /// }
    /// assert_eq!(closed, 3);
    /// assert_eq!(pool.take().unwrap().index(), 3);
    /// ```
    ///
    /// This passes over 64 free slots in one step, and over retired ones one by one. In the
    /// largest pool that is up to 1,024 steps before it finds a slot, so on a hot path count
    /// what your pool can cost.
    pub fn next_used(&mut self, from: u32) -> Option<Used> {
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_next_used(self.memory.as_mut_ptr(), from.into()) };
        let handle = Handle(self.word(1));
        match self.word(0) {
            DONE => Some(Used::Held(handle)),
            CLOSED => Some(Used::Closed(handle)),
            _ => None,
        }
    }

    /// Gives back slots and returns how many of them came back. Those whose life already
    /// ended through their handle are passed over, as [`release`](Self::release) refuses
    /// them.
    ///
    /// This does what `release` does for each slot, in fewer instructions.
    ///
    /// ```
    /// # use cada_pool::Pool;
    /// # let mut memory = [0; 100];
    /// # let mut pool = Pool::<()>::start(&mut memory, 64, 8).unwrap();
    /// let (a, b) = (pool.take().unwrap(), pool.take().unwrap());
    /// pool.release_handle(b.handle()).unwrap();
    /// assert_eq!(pool.release_many([a, b]), 1);
    /// ```
    pub fn release_many(&mut self, slots: impl IntoIterator<Item = Slot<T>>) -> usize {
        let mut slots = slots.into_iter();
        let mut released = 0;
        loop {
            let batch = self.batch();
            let room = batch.len();
            let mut count = 0;
            for (word, slot) in batch.iter_mut().zip(slots.by_ref()) {
                *word = slot.handle.0;
                count += 1;
            }
            released += self.release_batch(count);
            if count < room || room == 0 {
                return released;
            }
        }
    }

    /// Gives back the slots these handles name and returns how many came back. A handle
    /// that does not name a held slot is passed over; so is one that comes twice, the
    /// second time.
    pub fn release_handles(&mut self, handles: &[Handle]) -> usize {
        let mut released = 0;
        // A batch has at least one word.
        for handles in handles.chunks(self.batch().len().max(1)) {
            for (word, handle) in self.batch().iter_mut().zip(handles) {
                *word = handle.0;
            }
            released += self.release_batch(handles.len());
        }
        released
    }

    /// The words of a batch. What they hold between calls does not matter to the core: they
    /// are not part of what makes a pool well-formed (`Cada.Core.Pool.Wf.outside`).
    #[inline]
    fn batch(&mut self) -> &mut [u64] {
        self.memory.get_mut(self.batch_at..).unwrap_or(&mut [])
    }

    /// Gives back what the first `count` words of the batch name, and counts it.
    #[inline]
    fn release_batch(&mut self, count: usize) -> usize {
        // SAFETY: as in `take`; only words of the batch were written since, and any number
        // is a handle.
        unsafe { linked::cada_pool_release_many(self.memory.as_mut_ptr(), count as u64) };
        usize::try_from(self.word(1)).unwrap_or(0)
    }

    /// Gives back every held slot, whoever holds it, and also those that were dropped
    /// without being given back. Every [`Slot`] and [`Handle`] from before is refused
    /// from now on, so this is how to start again when a client goes away.
    ///
    /// The slots can be taken again at once. If something outside may still use them, close
    /// each instead, as [`next_used`](Self::next_used) shows. A slot that is closed already
    /// stays closed.
    ///
    /// This passes over all the slots, so it is not for a hot path.
    ///
    /// ```
    /// # use cada_pool::Pool;
    /// # let mut memory = [0; 100];
    /// # let mut pool = Pool::<()>::start(&mut memory, 64, 8).unwrap();
    /// let old = pool.take().unwrap();
    /// pool.release_all();
    /// let new = pool.take().unwrap();
    /// assert_eq!(new.index(), old.index());
    /// assert!(pool.resolve(old.handle()).is_err());
    /// assert!(pool.release(old).is_err()); // the new holder keeps the slot
    /// assert!(pool.resolve(new.handle()).is_ok());
    /// ```
    pub fn release_all(&mut self) {
        // SAFETY: as in `take`.
        unsafe { linked::cada_pool_release_all(self.memory.as_mut_ptr()) };
    }

    /// A word of the pool. Every pool has more than the two the core answers in.
    #[inline]
    fn word(&self, i: usize) -> u64 {
        self.memory.get(i).copied().unwrap_or(u64::MAX)
    }
}

impl<T> fmt::Debug for Pool<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Pool")
            .field("name", &self.name())
            .field("capacity", &self.word(2))
            .field("last_generation", &(self.word(3) >> 16))
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;

    #[test]
    fn the_constant_size_is_the_one_that_is_proved() {
        for capacity in 0..=MOST_SLOTS + 1 {
            for batch in [
                0,
                1,
                2,
                64,
                capacity / 2,
                capacity.saturating_sub(1),
                capacity,
                capacity + 1,
            ] {
                let proved = Pool::<()>::proved_words(capacity, batch);
                assert_eq!(Pool::<()>::words(capacity, batch), proved);
            }
        }
        for batch in 0..=MOST_SLOTS {
            let proved = Pool::<()>::proved_words(MOST_SLOTS, batch);
            assert_eq!(Pool::<()>::words(MOST_SLOTS, batch), proved);
        }
    }

    #[test]
    fn a_ticket_with_another_name_is_refused_and_changes_nothing() {
        const WORDS: usize = Pool::<()>::words(70, 3).unwrap();
        let mut memory = [0; WORDS];
        let mut pool =
            Pool::<()>::start_named(&mut memory, 70, 3, Generations::ALL, u64::MAX).unwrap();
        let slot = pool.take().unwrap();
        let ticket = pool.ticket(&slot);
        assert_eq!(ticket.to_words(), [u64::MAX, slot.handle().to_raw()]);
        for name in [0, 1, 1 << 63, u64::MAX - 1] {
            let other = Ticket::from_words([name, slot.handle().to_raw()]);
            assert_eq!(pool.resolve_ticket(other), Err(Stale));
            assert_eq!(pool.release_ticket(other), Err(Stale));
            assert_eq!(pool.close_ticket(other), Err(Stale));
            assert_eq!(pool.resolve_ticket(ticket), Ok(0));
        }
        pool.close_ticket(ticket).unwrap();
        let other = Ticket::from_words([1, slot.handle().to_raw()]);
        assert_eq!(pool.reuse_ticket(other), Err(Stale));
        assert_eq!(pool.take().unwrap().index(), 1);
        pool.reuse_ticket(ticket).unwrap();
        assert_eq!(pool.reuse_ticket(ticket), Err(Stale));
        let again = pool.take().unwrap();
        assert_eq!(again.index(), 0);
        assert_eq!(pool.resolve_ticket(ticket), Err(Stale));
        // Nothing that a pool does changes its name.
        pool.take_many(3, |_| ()).unwrap();
        pool.release(again).unwrap();
        pool.release_all();
        assert_eq!(pool.name(), u64::MAX);
    }

    #[test]
    fn only_possible_pools_start() {
        assert_eq!(Pool::<()>::words(0, 1), None);
        assert_eq!(Pool::<()>::words(1, 0), None);
        assert_eq!(Pool::<()>::words(4, 5), None);
        assert_eq!(Pool::<()>::words(65_537, 1), None);
        assert_eq!(Pool::<()>::words(u32::MAX, u32::MAX), None);
        assert_eq!(Pool::<()>::words(1, 1), Some(25));
        assert_eq!(
            Pool::<()>::words(65_536, 65_536),
            Some(22 + 65_536 + 1024 + 65_536)
        );
        let mut short = [0; 23];
        assert_eq!(
            Pool::<()>::start(&mut short, 1, 1).err(),
            Some(StartError::Memory(25))
        );
        assert_eq!(
            Pool::<()>::start(&mut short, 0, 1).err(),
            Some(StartError::Shape)
        );
    }

    #[test]
    fn old_contents_do_not_matter_and_nothing_past_the_end_is_touched() {
        const SPARE: u64 = 0xdead_beef;
        let words = Pool::<()>::words(65, 3).unwrap();
        let mut memory = std::vec![SPARE; words + 4];
        let mut pool = Pool::<()>::start(&mut memory, 65, 3).unwrap();
        let mut taken = std::vec::Vec::new();
        while pool.take_many(3, |s| taken.push(s)).is_ok() {}
        let indices: std::vec::Vec<u16> = taken.iter().map(Slot::index).collect();
        assert_eq!(indices, (0..65).collect::<std::vec::Vec<u16>>());
        assert!(taken.drain(..).all(|s| pool.release(s).is_ok()));
        assert_eq!(memory[words..], [SPARE; 4]);
    }

    #[test]
    fn a_slot_retires_instead_of_wrapping() {
        let mut memory = [0; 30];
        let mut pool = Pool::<()>::start(&mut memory, 2, 1).unwrap();
        // Slot 0 as it is before its last life: free, at generation 2^48 - 1.
        pool.memory[22] = 2 * ((1 << 48) - 1);
        let last = pool.take().unwrap();
        assert_eq!(last.handle().to_raw(), u64::MAX << 16);
        let handle = last.handle();
        pool.release(last).unwrap();
        assert_eq!(pool.resolve(handle), Err(Stale));
        // Only slot 1 is left.
        let other = pool.take().unwrap();
        assert_eq!(other.index(), 1);
        assert_eq!(pool.take().err(), Some(Exhausted));
        pool.release(other).unwrap();
        assert_eq!(pool.take().map(|s| s.index()), Ok(1));
    }

    #[test]
    fn a_range_of_generations_is_used_up_and_kept_to() {
        assert_eq!(Generations::new(1, 0), None);
        assert_eq!(Generations::new(0, 1 << 48), None);
        assert_eq!(Generations::new(0, (1 << 48) - 1), Some(Generations::ALL));
        let mut memory = [0; 30];
        let range = Generations::new(5, 6).unwrap();
        let mut pool = Pool::<()>::start_in(&mut memory, 2, 2, range).unwrap();
        let raw = |index: u64, generation: u64| Handle::from_raw(generation << 16 | index);
        for expected in [raw(0, 5), raw(0, 6), raw(1, 5), raw(1, 6)] {
            let slot = pool.take().unwrap();
            assert_eq!(slot.handle(), expected);
            for generation in (0..10).filter(|&g| raw(slot.index().into(), g) != expected) {
                let other = raw(slot.index().into(), generation);
                assert_eq!(pool.resolve(other), Err(Stale));
                assert_eq!(pool.release_handle(other), Err(Stale));
            }
            pool.release(slot).unwrap();
        }
        assert_eq!(pool.take().err(), Some(Exhausted));
        // The batch limit shares a word with the range.
        let last = Generations::new((1 << 48) - 1, (1 << 48) - 1).unwrap();
        let mut memory = std::vec![0; Pool::<()>::words(65_536, 65_536).unwrap()];
        let mut pool = Pool::<()>::start_in(&mut memory, 65_536, 65_536, last).unwrap();
        assert_eq!(pool.take_many(u32::MAX, |_| ()), Ok(65_536));
        pool.release_all();
        assert_eq!(pool.take().err(), Some(Exhausted));
    }

    #[test]
    fn a_run_is_consecutive_and_in_one_group() {
        let mut memory = [0; 400];
        let mut pool = Pool::<()>::start(&mut memory, 130, 64).unwrap();
        let run = |pool: &mut Pool<()>, length| {
            let mut slots = std::vec::Vec::new();
            pool.take_run(length, |s| slots.push(s)).map(|()| slots)
        };
        let first = |slots: &[Slot<()>]| {
            assert!(slots.windows(2).all(|w| w[0].index() + 1 == w[1].index()));
            (slots[0].index(), slots.len())
        };
        for length in [0, 65, u32::MAX] {
            assert_eq!(run(&mut pool, length).err(), Some(RunError::Length));
        }
        let a = run(&mut pool, 60).unwrap();
        assert_eq!(first(&a), (0, 60));
        // Four slots are left before 64, so a run of five starts there.
        let b = run(&mut pool, 5).unwrap();
        assert_eq!(first(&b), (64, 5));
        let c = run(&mut pool, 4).unwrap();
        assert_eq!(first(&c), (60, 4));
        assert_eq!(run(&mut pool, 64).err(), Some(RunError::Exhausted));
        // The last group has only two.
        let d = run(&mut pool, 59).unwrap();
        assert_eq!(first(&d), (69, 59));
        assert_eq!(run(&mut pool, 3).err(), Some(RunError::Exhausted));
        assert_eq!(first(&run(&mut pool, 2).unwrap()), (128, 2));
        assert_eq!(run(&mut pool, 1).err(), Some(RunError::Exhausted));
        // Slots are given back one by one, and a gap has to be long enough.
        for slot in a.into_iter().filter(|s| s.index() % 8 != 7) {
            pool.release(slot).unwrap();
        }
        assert_eq!(run(&mut pool, 8).err(), Some(RunError::Exhausted));
        assert_eq!(first(&run(&mut pool, 7).unwrap()), (0, 7));
        // A run is no longer than a batch.
        let mut memory = [0; 100];
        let mut pool = Pool::<()>::start(&mut memory, 40, 8).unwrap();
        assert_eq!(run(&mut pool, 9).err(), Some(RunError::Length));
        assert_eq!(first(&run(&mut pool, 8).unwrap()), (0, 8));
    }

    #[test]
    fn a_handle_released_outside_ends_the_slot() {
        let mut memory = [0; 100];
        let mut pool = Pool::<()>::start(&mut memory, 64, 8).unwrap();
        let slot = pool.take().unwrap();
        pool.release_handle(slot.handle()).unwrap();
        let next = pool.take().unwrap();
        assert_eq!(next.index(), slot.index());
        // The old holder cannot free the new holder's slot.
        assert_eq!(pool.release(slot), Err(Stale));
        assert_eq!(pool.resolve(next.handle()), Ok(0));
        pool.release(next).unwrap();
    }

    #[test]
    fn releasing_all_does_not_bring_back_a_retired_slot() {
        let mut memory = [0; 30];
        let mut pool = Pool::<()>::start(&mut memory, 2, 1).unwrap();
        // Slot 0 is about to live its last life.
        pool.memory[22] = 2 * ((1 << 48) - 1);
        let last = pool.take().unwrap();
        pool.release_all();
        assert_eq!(pool.release(last), Err(Stale));
        pool.release_all();
        assert_eq!(pool.take().map(|s| s.index()), Ok(1));
        assert_eq!(pool.take().err(), Some(Exhausted));
        // Slot 1 was dropped without being given back.
        pool.release_all();
        assert_eq!(pool.take().map(|s| s.index()), Ok(1));
    }

    #[test]
    fn many_slots_come_back_in_batches() {
        let mut memory = [0; 400];
        let mut pool = Pool::<()>::start(&mut memory, 130, 8).unwrap();
        for total in [0, 1, 7, 8, 9, 16, 130] {
            let slots: std::vec::Vec<_> = (0..total).map(|_| pool.take().unwrap()).collect();
            let handles: std::vec::Vec<_> = slots.iter().map(Slot::handle).collect();
            assert_eq!(pool.release_many(slots), total);
            assert!(handles.iter().all(|&h| pool.resolve(h) == Err(Stale)));
            assert_eq!(pool.release_handles(&handles), 0);
            let again: std::vec::Vec<_> = (0..total).map(|_| pool.take().unwrap()).collect();
            let handles: std::vec::Vec<_> = again.iter().map(Slot::handle).collect();
            assert_eq!(pool.release_handles(&handles), total);
            assert_eq!(pool.release_many(again), 0);
        }
        // Each slot is free once: a handle that comes twice counts once.
        let slot = pool.take().unwrap();
        assert_eq!(slot.index(), 0);
        let twice = [slot.handle(), slot.handle(), Handle::from_raw(u64::MAX)];
        assert_eq!(pool.release_handles(&twice), 1);
        let mut taken = 0;
        while pool.take_many(8, |_| taken += 1).is_ok() {}
        assert_eq!(taken, 130);
    }

    #[test]
    fn a_closed_slot_is_not_handed_out_before_reuse() {
        let mut memory = [0; 30];
        let mut pool = Pool::<()>::start(&mut memory, 3, 3).unwrap();
        let slot = pool.take().unwrap();
        let handle = slot.handle();
        let closed = pool.close(slot).unwrap();
        assert_eq!((closed.index(), closed.handle()), (0, handle));
        assert_eq!(pool.resolve(handle), Err(Stale));
        assert_eq!(pool.release_handle(handle), Err(Stale));
        assert_eq!(pool.release_handles(&[handle]), 0);
        assert_eq!(pool.close_handle(handle), Err(Stale));
        // Neither a batch nor emptying the pool brings it back.
        assert_eq!(pool.take_many(3, |s| assert_ne!(s.index(), 0)), Ok(2));
        pool.release_all();
        assert_eq!(pool.take_run(3, |_| ()), Err(RunError::Exhausted));
        assert_eq!(pool.take().map(|s| s.index()), Ok(1));
        // Only the handle it was closed under does, and once.
        for near in [handle.0 + 1, handle.0 + (1 << 16), handle.0 + 3, u64::MAX] {
            assert_eq!(pool.reuse_handle(Handle(near)), Err(Stale));
        }
        pool.reuse(closed).unwrap();
        assert_eq!(pool.reuse_handle(handle), Err(Stale));
        let next = pool.take().unwrap();
        assert_eq!(next.handle().to_raw(), 1 << 16);
        assert_eq!(pool.reuse_handle(next.handle()), Err(Stale));
        assert_eq!(pool.resolve(handle), Err(Stale));
        assert_eq!(pool.resolve(next.handle()), Ok(0));
    }

    #[test]
    fn a_closed_slot_retires_at_reuse_after_its_last_generation() {
        let mut memory = [0; 30];
        for last in [0, (1 << 48) - 1] {
            let range = Generations::new(last, last).unwrap();
            let mut pool = Pool::<()>::start_in(&mut memory, 1, 1, range).unwrap();
            let slot = pool.take().unwrap();
            let handle = slot.handle();
            let closed = pool.close(slot).unwrap();
            assert_eq!(pool.next_used(0), Some(Used::Closed(handle)));
            pool.reuse(closed).unwrap();
            assert_eq!(pool.next_used(0), None);
            assert_eq!(pool.take().err(), Some(Exhausted));
            assert_eq!(pool.reuse_handle(handle), Err(Stale));
        }
    }

    #[test]
    fn every_slot_that_is_out_is_found() {
        let mut memory = [0; 400];
        let mut pool = Pool::<()>::start(&mut memory, 130, 8).unwrap();
        let find = |pool: &mut Pool<()>| {
            let mut found = std::vec::Vec::new();
            while let Some(used) =
                pool.next_used(found.last().map_or(0, |u: &Used| u32::from(u.index()) + 1))
            {
                found.push(used);
            }
            found
        };
        assert_eq!(find(&mut pool), []);
        let slots: std::vec::Vec<_> = (0..130).map(|_| pool.take().unwrap()).collect();
        let mut out = std::vec::Vec::new();
        for slot in slots {
            let handle = slot.handle();
            match slot.index() {
                0 | 64 | 129 => {
                    let _ = pool.close(slot).unwrap();
                    out.push(Used::Closed(handle));
                }
                // Dropped without being given back.
                1 | 63 | 100 => out.push(Used::Held(handle)),
                _ => pool.release(slot).unwrap(),
            }
        }
        assert_eq!(find(&mut pool), out);
        for from in [130, u32::MAX] {
            assert_eq!(pool.next_used(from), None);
        }
        for used in out {
            match used {
                Used::Held(handle) => pool.release_handle(handle).unwrap(),
                Used::Closed(handle) => pool.reuse_handle(handle).unwrap(),
            }
        }
        assert_eq!(find(&mut pool), []);
    }

    #[test]
    fn the_first_slot_that_is_out_is_found_from_every_index() {
        // The last group has 64 slots, 1 slot, 2 slots or 63.
        for capacity in [1_u16, 63, 64, 65, 130, 192, 255] {
            let mut memory = std::vec![0; 600];
            let range = Generations::new(0, 1).unwrap();
            let size = capacity.into();
            let mut pool = Pool::<()>::start_in(&mut memory, size, 1, range).unwrap();
            let mut seed = u32::from(capacity);
            for sparse in [2, 5, 40, 400] {
                // Take what is free, then give most of it back. Slots retire on the way.
                while pool.take().is_ok() {}
                let mut expected = std::vec![None; capacity.into()];
                for index in 0..capacity {
                    let Some(used) = pool.next_used(index.into()).filter(|u| u.index() == index)
                    else {
                        continue; // retired
                    };
                    seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                    expected[usize::from(index)] = match (used, (seed >> 16) % sparse) {
                        (Used::Held(handle), 0) => {
                            pool.close_handle(handle).unwrap();
                            Some(Used::Closed(handle))
                        }
                        (Used::Held(_) | Used::Closed(_), 1) => Some(used),
                        (Used::Held(handle), _) => {
                            pool.release_handle(handle).unwrap();
                            None
                        }
                        (Used::Closed(handle), _) => {
                            pool.reuse_handle(handle).unwrap();
                            None
                        }
                    };
                }
                for from in 0..usize::from(capacity) + 70 {
                    let first = expected.iter().skip(from).find_map(|&used| used);
                    assert_eq!(pool.next_used(from as u32), first, "{capacity} {from}");
                }
                assert_eq!(pool.next_used(u32::MAX), None);
            }
        }
    }

    #[test]
    fn asking_for_none_is_not_refused() {
        let mut memory = [0; 30];
        let mut pool = Pool::<()>::start(&mut memory, 1, 1).unwrap();
        let slot = pool.take().unwrap();
        assert_eq!(pool.take_many(0, |_| ()), Ok(0));
        assert_eq!(pool.take_many(1, |_| ()), Err(Exhausted));
        pool.release(slot).unwrap();
    }
}
