// SPDX-License-Identifier: MIT
//! Reads vectors, which are decimal numbers with white space between them.

use core::str::SplitAsciiWhitespace;

/// Why a replay failed. The number is how many calls had agreed before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    /// The vectors are not in their format, or there are too few.
    Malformed(usize),
    /// A call answered something else than the specification.
    Differs(usize),
}

/// The numbers that are left, and how many calls have agreed.
pub(crate) struct Vectors {
    numbers: SplitAsciiWhitespace<'static>,
    pub(crate) agreed: usize,
}

impl Vectors {
    /// Starts at the first number.
    pub(crate) fn new(text: &'static str) -> Self {
        Self {
            numbers: text.split_ascii_whitespace(),
            agreed: 0,
        }
    }

    /// The next number, or `None` at the end.
    pub(crate) fn first(&mut self) -> Result<Option<u64>, Failure> {
        let malformed = self.malformed();
        self.numbers
            .next()
            .map(|n| n.parse().map_err(|_| malformed))
            .transpose()
    }

    /// The next number, which must be there.
    pub(crate) fn next(&mut self) -> Result<u64, Failure> {
        self.first()?.ok_or(self.malformed())
    }

    /// The next number, which must fit 32 bits.
    pub(crate) fn small(&mut self) -> Result<u32, Failure> {
        u32::try_from(self.next()?).map_err(|_| self.malformed())
    }

    /// Counts a call that agreed, or fails.
    pub(crate) fn check(&mut self, agrees: bool) -> Result<(), Failure> {
        if !agrees {
            return Err(Failure::Differs(self.agreed));
        }
        self.agreed += 1;
        Ok(())
    }

    /// How many calls agreed, if there were at least this many.
    pub(crate) fn finish(self, fewest: usize) -> Result<usize, Failure> {
        if self.agreed < fewest {
            return Err(self.malformed());
        }
        Ok(self.agreed)
    }

    /// The failure of vectors that are not in their format.
    pub(crate) fn malformed(&self) -> Failure {
        Failure::Malformed(self.agreed)
    }
}
