// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! As `ok_loop_invariant_callee_local_address`, with `mark` called from the invariant through
//! another function: the invariant's copies call copies of the functions that they call, so the
//! copy of `outer` calls a copy of `mark`.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn mark(n: usize) -> bool {
    let mut local = n;
    let p = &raw mut local;
    unsafe { *p = 1 };
    local == 1
}

#[inline(never)]
fn outer(n: usize) -> bool {
    mark(n)
}

#[kani::proof]
fn ok_loop_invariant_callee_chain_local_address() {
    let mut i: usize = 0;
    assert!(mark(5));
    #[kani::loop_invariant(i <= 2 && outer(i))]
    #[kani::loop_modifies(&i)]
    while i < 2 {
        i += 1;
    }
    assert!(i == 2);
}
