// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode, the stub of a footprint (`rd(s), wr(t)`) whose body reads a slice in a loop
//! with a contract and writes the sum through `t` after the loop passes its gate, and its events
//! are the caller's: the caller reads through a shared reference it made before the call, which
//! the stub's write disables, and Kani reports the read (Miri: undefined behavior at the read).

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::footprint(rd(s), wr(t))]
#[kani::modifies(t)]
fn sum_into(s: &[u8], t: &mut u8) {
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    let len = s.len();
    #[kani::loop_invariant(i <= len)]
    while i < len {
        acc = acc.wrapping_add(s[i]);
        i += 1;
    }
    *t = acc;
}

#[kani::proof_for_contract(sum_into)]
#[kani::pointer_harness(3)]
fn check_sum_into() {
    let b: [u8; 2] = kani::any();
    let mut c: u8 = kani::any();
    sum_into(&b, &mut c);
}

#[kani::proof]
#[kani::stub_verified(sum_into)]
fn caller() {
    let a = [1u8, 2u8];
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    sum_into(&a, unsafe { &mut *px });
    let _v = *s;
}
