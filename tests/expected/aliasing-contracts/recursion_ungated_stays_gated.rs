// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options -Z aliasing-footprints-ungated --cbmc-args --object-bits 12

//! In the ungated mode, the stub of a recursive function keeps its gate at every call, the inner
//! call of its own proof and a caller's: inside the proof of its footprint the stub is the
//! induction's hypothesis, and the stub soundness proof covers no other call. The gate's message
//! names the reason.

#[kani::footprint(if n > 0 { rd(r), wr(r) })]
#[kani::requires(n <= 1)]
#[kani::modifies(r)]
#[kani::recursion]
fn count(r: &mut u8, n: u8) {
    if n > 0 {
        *r = r.wrapping_add(1);
        count(r, n - 1);
    }
}

#[kani::proof_for_contract(count)]
fn check_count() {
    let mut x: u8 = kani::any();
    count(&mut x, kani::any());
}

#[kani::proof]
#[kani::stub_verified(count)]
fn caller() {
    let mut x = 0u8;
    count(&mut x, 1);
    let _v = x;
}
