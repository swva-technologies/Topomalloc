<!-- SPDX-License-Identifier: MIT -->

<h1 align="center">Cada</h1>

<p align="center">
  Proved memory allocator cores, specified and verified in Lean 4.
</p>

<p align="center">
  <a href="https://github.com/swva-technologies/cada/actions/workflows/ci.yml">
    <img alt="CI" src="https://img.shields.io/github/actions/workflow/status/swva-technologies/cada/ci.yml?branch=main&label=CI" />
  </a>
  <img alt="Version" src="https://img.shields.io/badge/version-v0.6.2-blue" />
  <img alt="Lean" src="https://img.shields.io/badge/Lean-4.28.0-10b981" />
  <img alt="License" src="https://img.shields.io/badge/license-MIT-informational" />
</p>

Cada holds the memory allocator cores for
[Odo](https://github.com/swva-technologies/odo), a virtual machine monitor for the
seLe4n microkernel. The cores do not depend on seLe4n.

| Core | What it does |
|------|--------------|
| Block tree | a binary buddy allocator over fixed power-of-two roots; decides who owns which physical block |
| Pool | fixed slots with checked handles, for work that may not allocate |
| Region heap | a small heap inside one fixed region, built from the other two |

## Status

| Attribute | Value |
|-----------|-------|
| Version | `0.6.2` |
| Specifications | written, and every promised theorem proved |
| Running cores | pool and block tree: written, proved to match their specifications, and linked into Rust. Region heap: **not written yet** |
| Trusted | Lean's kernel and three standard axioms: `propext`, `Classical.choice`, `Quot.sound`. For running code, also Lean's compiler, the C and Rust compilers, a one-line load and a one-line store |

The name is short for *cadastre*, the public register of who owns which parcel of
land. The project was called TopoMalloc until 0.6.0.

There is nothing here to link as `malloc`. The general-purpose Linux allocator this
repository used to hold was retired in 0.5.0. Its last version is 0.4.5, at commit
[`bd318a8`](https://github.com/swva-technologies/cada/tree/bd318a8b200c968237c91c95ec17b1b3c76427da).

## Where to start

- [`lean/CadaAudit/Surface.lean`](lean/CadaAudit/Surface.lean) — every
  promised statement in one file, checked against its proof.
- [`planning/ALLOC_CORES.md`](planning/ALLOC_CORES.md) — the design, the theorem
  table, the conditions the statements carry, and what is still owed.
- [`docs/DECISIONS.md`](docs/DECISIONS.md) and
  [`docs/CONVENTIONS.md`](docs/CONVENTIONS.md) — decisions and rules in force.

| Path | Holds |
|------|-------|
| `lean/Cada`, `lean/CadaAudit` | the specifications, the running cores, their proofs, and the audits |
| `crates/cada-pool`, `crates/cada-tree` | the pool and the block tree for Rust: `no_std`, no allocation, no dependencies |
| `crates/cada-image` | a test program that replays the specification on the target |
| `lean/CadaTable`, `tools/size-class-gen` | a generated size-class table and its proofs, kept from the Linux allocator |
| `xtask/` | the build and CI driver |
| `docs/dev_history/` | records of the retired allocator |

## Build and check

```sh
cargo xtask setup     # install the pinned Lean toolchain
cargo xtask ci        # everything CI runs
cargo xtask lean      # only the proofs and their audits
cargo xtask image     # only the run on an emulated Cortex-A76; needs qemu-system-aarch64
```

## License

MIT. See [`LICENSE`](LICENSE).
