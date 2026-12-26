// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop whose only write goes through a pointer a callee loads from memory, a root the compiler
//! cannot name: a shared reference made from the raw pointer before the loop is read after it,
//! which the callee's writes disabled (Miri: undefined behavior at the read). The harness fails:
//! the watched-tag monitor reports the read, the tag-table monitor the callee's access through a
//! pointer whose tag the head forgot. Such a root keeps the wider set of slots its writes may
//! activate.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

struct Holder {
    p: *mut u8,
}

#[inline(never)]
fn bump(h: &Holder) {
    unsafe { *h.p = (*h.p).wrapping_add(1) };
}

#[kani::proof]
fn callee_loaded_write_stale() {
    let mut x = 0u8;
    let p = &raw mut x;
    let s = unsafe { &*p };
    let h = Holder { p };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, h.p)]
    while i < 2 {
        bump(&h);
        i += 1;
    }
    let _v = *s;
}
