// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the proofs of footprints (`wr(x)`, `wr(v)`) whose functions write through a
//! `&mut` argument in a loop with a contract verify, a byte twice and every element of a slice
//! (with a `loop_modifies` clause): the loop's uses of the reference access only its pointee, so
//! its writes activate only the slots above it, and the head keeps the caller's other slots at the
//! byte, such as a Reserved one with interior mutability that the writes are foreign to. The callers
//! read the memory after the call, and every harness verifies (Miri: no undefined behavior).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(wr(x))]
#[kani::modifies(x)]
fn set_twice(x: &mut u8) {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &*x)]
    while i < 2 {
        *x = i;
        i += 1;
    }
}

#[kani::footprint(wr(v))]
#[kani::modifies(v)]
fn zero(v: &mut [u8]) {
    let len = v.len();
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= len)]
    #[kani::loop_modifies(&i, &*v)]
    while i < len {
        v[i] = 0;
        i += 1;
    }
}

#[kani::proof_for_contract(set_twice)]
#[kani::pointer_harness(1)]
fn check_set_twice() {
    let mut b: u8 = kani::any();
    set_twice(&mut b);
}

#[kani::proof_for_contract(zero)]
#[kani::pointer_harness(2)]
fn check_zero() {
    let mut a: [u8; 2] = kani::any();
    zero(&mut a);
}

#[kani::proof]
#[kani::stub_verified(set_twice)]
fn caller_set_twice() {
    let mut x = 0u8;
    let px = &raw mut x;
    set_twice(unsafe { &mut *px });
    let _v = unsafe { *px };
}

#[kani::proof]
#[kani::stub_verified(zero)]
fn caller_zero() {
    let mut a = [1u8, 2u8];
    let pa = &raw mut a;
    zero(unsafe { &mut *pa });
    let _v = unsafe { (*pa)[1] };
}
