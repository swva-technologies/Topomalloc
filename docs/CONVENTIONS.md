<!-- SPDX-License-Identifier: MIT -->
# Conventions

## Proofs

- No `sorry`, `admit`, `axiom` or `native_decide`. `AllocCore` builds with warnings
  as errors, and its audit allows only `propext`, `Classical.choice` and
  `Quot.sound`.
- `AllocCore` imports only `Init` and `Std`. Specifications never import proofs.
- Every declaration in `AllocCore` has a docstring. `autoImplicit` is off.
- A promised statement is restated in `lean/AllocCoreAudit/Surface.lean` in terms a
  reader can check without the library's lemmas. Change it only in a pull request
  that says so. A statement that turns out false is reported, never weakened
  quietly.
- Theorems and definitions follow Lean's own naming: `snake_case` for theorems,
  `lowerCamelCase` for definitions, `UpperCamelCase` for types. Hypotheses start
  with `h`.
- No hard tabs or trailing whitespace; files end with a newline.

## Running cores

These bind the cores when they are written. See
[`planning/ALLOC_CORES.md`](../planning/ALLOC_CORES.md).

- The code that runs is the Lean core. Never write it again in Rust, and never model
  Rust code by hand in Lean.
- A core allocates nothing, uses machine words, and is total on every input.
- A Rust face is `no_std`, without `alloc` and without external crates,
  dev-dependencies included.
- `unsafe` appears only at calls into the linked core. Every `unsafe` block carries a
  `// SAFETY:` comment.
- Failure is an explicit `Result`. Nothing panics on caller input.

## Generated table

`lean/TopoMalloc/Generated/SizeClasses.lean` is generated from
`tools/size-class-gen/size-classes.json`. Never edit it by hand: edit the JSON and
run `cargo xtask gen`. CI fails on any difference.

## Rust tools

- `rustfmt` and `clippy -D warnings` are gates.
- `xtask` has no dependencies, so it builds before anything is fetched.

## Every file

- Source and configuration files start with an `SPDX-License-Identifier: MIT` header.
- Markdown is linted.
