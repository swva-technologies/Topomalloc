<!-- SPDX-License-Identifier: MIT -->
# Security policy

A wrong allocator is a memory-safety hole in everything that links it. For the
proved cores, a hole can also be a statement that promises less than it seems to.

## Supported versions

Only the latest version and `main`. The Linux allocator (versions up to 0.4.5) is
retired and gets no fixes.

## Reporting a vulnerability

**Please do not open a public issue.** Use GitHub's "Report a vulnerability" on the
repository, or email the maintainer at the address in the commit history. Include the
commit, a description, and a reproducer if you have one.

We aim to acknowledge a report within a few days and to agree a fix and disclosure
date with you.

## In scope

- A theorem in `lean/AllocCoreAudit/Surface.lean` whose statement does not mean what
  its comment says, or that holds only because its hypotheses cannot be met.
- A way past the audit: an axiom, `sorry` or outside import that it does not catch.
- Once the running cores exist: any input that makes one hand out overlapping memory,
  accept a bad free or a stale handle, or panic.
- A weakness in the build or CI.
