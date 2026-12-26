// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The twins of `ungated_loop_head_write_ref_verified`: the same proofs verify, and each caller reads
//! through a shared reference it made before the call, which the stub's write disables; Kani
//! reports the read (Miri: undefined behavior at the read).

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
    let s = unsafe { &*px };
    set_twice(unsafe { &mut *px });
    let _v = *s;
}

#[kani::proof]
#[kani::stub_verified(zero)]
fn caller_zero() {
    let mut a = [1u8, 2u8];
    let pa = &raw mut a;
    let s = unsafe { &(*pa)[1] };
    zero(unsafe { &mut *pa });
    let _v = *s;
}
