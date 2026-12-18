// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that passes `&raw mut z`, a raw borrow of a local of its body, to a
//! function that writes through it. The pointer has the root tag of `z`'s allocation and names
//! `z`'s object among the loop's roots, so `r`, which the loop never accesses, stays valid.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn poke(p: *mut u8) -> bool {
    unsafe { *p = 0 };
    true
}

#[kani::proof]
fn ok_loop_contract_raw_borrow_of_body_local() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r: &u8 = unsafe { &*p };
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        let mut z = 1u8;
        let _ = poke(&raw mut z);
        i += 1;
    }
    let v: u8 = *r;
    let _ = v;
}
