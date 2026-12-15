// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that stores a pointer in a struct each iteration and calls a function
//! that copies the pointer out with `copy_nonoverlapping`, which moves its tag without
//! dereferencing it, and writes through the copy. The write disables a reference created before
//! the loop, and the read through that reference in the second iteration is undefined behavior.
//! The loop runs code, so the pointer it stores is a write root, and the head does not keep the
//! reference usable.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]
#![feature(core_intrinsics)]
#![allow(internal_features)]

struct S {
    p: *mut i32,
}

#[inline(never)]
fn poke(s: &S) {
    let mut q: *mut i32 = core::ptr::null_mut();
    unsafe { core::intrinsics::copy_nonoverlapping(&raw const s.p, &raw mut q, 1) };
    unsafe { *q = 5 };
}

#[cfg_attr(kani, kani::proof)]
fn ub_loop_contract_callee_copies_stored_ptr() {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    let r: &mut i32 = unsafe { &mut *p };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2))]
    #[cfg_attr(kani, kani::loop_modifies(&i, &sum, p))]
    while i < 2 {
        sum = sum.wrapping_add(*r);
        let s = S { p };
        poke(&s);
        i += 1;
    }
}
