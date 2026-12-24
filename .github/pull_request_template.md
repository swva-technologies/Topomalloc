<!-- SPDX-License-Identifier: MIT -->
## What & why

<!-- What changes, and which row of planning/ALLOC_CORES.md it belongs to. -->

## Definition of Done

<!-- Tick every box or explain the exception. -->

- [ ] `cargo xtask ci` passes.
- [ ] No `sorry`, `axiom` or `native_decide`; the AllocCore audit passes.
- [ ] Any change to `lean/AllocCoreAudit/Surface.lean` is described above, and no
      promised statement got weaker without saying so.
- [ ] A new promised statement is in `Surface.lean` and in the theorem table.
- [ ] A new gate was tested by breaking what it checks.
- [ ] The generated table was not edited by hand.
- [ ] Documents match the code, and the version is bumped.

## Security review

- [ ] Not applicable, **or** `security-review` was run because this adds or changes
      running code, `unsafe`, or the audit.
