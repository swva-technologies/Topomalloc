// SPDX-License-Identifier: MIT
//! Links the proved region heap. `crates/build/core.rs` says how.

#[path = "../build/core.rs"]
mod core;

use core::{Call, Core};

/// Every call of the core.
const CALLS: &[Call] = &[
    Call {
        name: "start",
        module: "Heap",
        rust: "(align_order: u64, words: u64, tree: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "alloc",
        module: "Heap",
        rust: "(heap: *mut u64, size: u64, align: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t)",
    },
    Call {
        name: "free",
        module: "Heap",
        rust: "(heap: *mut u64, offset: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "usable_size",
        module: "Heap",
        rust: "(heap: *mut u64, offset: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
];

fn main() {
    Core {
        prefix: "cada_heap",
        modules: &[
            "SlotBits",
            "HeapWords",
            "HeapLists",
            "HeapLocate",
            "HeapFind",
            "HeapMark",
            "HeapSlab",
            "HeapTake",
            "HeapAlloc",
            "HeapFree",
            "HeapStart",
            "HeapReserve",
            "Heap",
        ],
        borrowed: &[
            "Word",
            "NodeWord",
            "TreeEdit",
            "BlockTree",
            "TreePlan",
            "TreeCarve",
            "TreeTake",
            "TreePlace",
        ],
        calls: CALLS,
        readers: &[],
    }
    .link();
}
