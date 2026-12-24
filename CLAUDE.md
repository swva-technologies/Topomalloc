# CLAUDE.md — TopoMalloc project rules

These rules bind every contributor, human or agent. This file holds durable rules
only: status and design live in `planning/ALLOC_CORES.md`, decisions in
`docs/DECISIONS.md`.

## What this project is

TopoMalloc holds the proved memory allocator cores for Odo, a virtual machine monitor
for the seLe4n microkernel: a block tree, a slot pool and a region heap. They are
specified and proved in Lean 4 and will be compiled to C and linked into Rust.
Topomalloc supplies the mechanism; Odo supplies the policy and every kernel call.
Lean 4.28.0, workspace version `0.5.0`.

The general-purpose Linux allocator was retired in 0.5.0. Commit `bd318a8` is the last
with its code. Do not bring any of it back.

## Commands

```bash
cargo xtask setup           # install the pinned Lean toolchain
cargo xtask ci              # the exact sequence CI runs: fmt, gen --check, lint, test, doc, lean
cargo xtask lean            # lake build, lake exe check, and the AllocCore audit
cargo xtask gen [--check]   # regenerate / verify the size-class table (G-table)
cargo xtask lint            # clippy -D warnings, SPDX, Lean style, markdownlint, shellcheck, deny
cargo xtask test            # the Rust tests
cargo xtask fmt --check
```

`cargo xtask` is the single entry point for developers and CI. Lean steps are skipped
locally with a notice when `lake` is missing; CI always runs them.

## Absolute rules

- **No `sorry`, `admit`, `axiom` or `native_decide`.** `AllocCore`'s theorems may use
  only `propext`, `Classical.choice` and `Quot.sound`.
- **`lean/AllocCore` imports only Lean core and `Std`,** never `TopoMalloc` or seLe4n.
  Specifications never import proofs. `lean/AllocCoreAudit/Audit.lean` enforces both.
- **A promised statement changes only in `lean/AllocCoreAudit/Surface.lean`,** in a pull
  request that says so. If one turns out false or too strong, stop and report it.
  Never weaken it quietly.
- **The running code is the proved code.** Never write a core twice, as Rust beside a
  Lean model. No running core is written before Odo's pilot (VM2.8) confirms the
  linking form.
- **A core allocates nothing, never panics, and is total on every input,** with steps
  bounded by its configuration.
- **No external crates in a core's Rust face,** dev-dependencies included. It is
  `no_std` without `alloc`. `unsafe` appears only at calls into the linked core, each
  with a `// SAFETY:` comment.
- **No speed claim without a measurement.**
- **Never hand-edit the generated table,**
  `lean/TopoMalloc/Generated/SizeClasses.lean`. Edit
  `tools/size-class-gen/size-classes.json` and run `cargo xtask gen`.
- **Every source file starts with an `SPDX-License-Identifier: MIT` header.**

## Working rules

- Keep Lean at the version seLe4n and Odo use. Odo's final theorem imports all three.
- State theorems so another project can use them: take the kernel or caller as a
  parameter, as `drive` does.
- Lean: `snake_case` theorems, `lowerCamelCase` definitions, `UpperCamelCase` types,
  `h`-prefixed hypotheses. Every `AllocCore` declaration has a docstring.
- Test a new gate by breaking what it checks and confirming it fails.
- Remove retired code in the change that supersedes it.
- Use precise edits on existing files, not whole-file rewrites. Never let a background
  agent write a file you may also edit.

## Documentation

When behavior, theorems or status change, update in the same pull request:
`planning/ALLOC_CORES.md`, `README.md`, `lean/README.md`, and `docs/DECISIONS.md` or
`docs/CONVENTIONS.md` if a decision or rule changes. Do not read or update
`docs/dev_history/`; it records retired work.

## Versions

Every pull request bumps the patch version unless it says otherwise. A breaking change
bumps the minor version while the project is 0.x. Sites: `Cargo.toml`, `Cargo.lock`,
`README.md` (badge and table), this file, and the status line of
`planning/ALLOC_CORES.md`.

## Pull requests

Never put a session URL (`https://claude.ai/code/session_*`) in a pull request, commit
or document. Cite a document, theorem name, pull request number or commit instead.

## Vulnerability reporting

If you find a possible vulnerability, here, in seLe4n or in Odo, stop and report it to
the maintainer. See `SECURITY.md`.
