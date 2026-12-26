// SPDX-License-Identifier: MIT
//! Links the proved slot pool. `crates/build/core.rs` says how.

#[path = "../build/core.rs"]
mod core;

use core::{Call, Core};

/// Every call of the core.
const CALLS: &[Call] = &[
    Call {
        name: "words",
        module: "PoolStart",
        rust: "(capacity: u64, batch: u64) -> u64",
        c: "uint64_t(uint64_t, uint64_t)",
    },
    Call {
        name: "start",
        module: "PoolStart",
        rust: "(capacity: u64, batch: u64, first: u64, last: u64, name: u64, memory: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "take",
        module: "PoolTake",
        rust: "(pool: *mut u64) -> *mut u64",
        c: "lean_object *(lean_object *)",
    },
    Call {
        name: "take_many",
        module: "PoolTake",
        rust: "(pool: *mut u64, most: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "take_run",
        module: "PoolRun",
        rust: "(pool: *mut u64, length: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "resolve",
        module: "Pool",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "release_handle",
        module: "Pool",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "release_many",
        module: "PoolGive",
        rust: "(pool: *mut u64, handles: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "close",
        module: "PoolClose",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "reuse",
        module: "PoolClose",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "next_used",
        module: "PoolClose",
        rust: "(pool: *mut u64, start: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "release_all",
        module: "PoolEnd",
        rust: "(pool: *mut u64) -> *mut u64",
        c: "lean_object *(lean_object *)",
    },
    Call {
        name: "resolve_ticket",
        module: "PoolTicket",
        rust: "(pool: *mut u64, name: u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "release_ticket",
        module: "PoolTicket",
        rust: "(pool: *mut u64, name: u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "close_ticket",
        module: "PoolTicket",
        rust: "(pool: *mut u64, name: u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "reuse_ticket",
        module: "PoolTicket",
        rust: "(pool: *mut u64, name: u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
];

fn main() {
    Core {
        prefix: "cada_pool",
        modules: &[
            "Word",
            "Index",
            "IndexUpdate",
            "Pool",
            "PoolTake",
            "PoolGive",
            "PoolClose",
            "PoolTicket",
            "PoolStart",
            "PoolEnd",
            "PoolRun",
        ],
        borrowed: &[],
        calls: CALLS,
        readers: &[],
    }
    .link();
}
