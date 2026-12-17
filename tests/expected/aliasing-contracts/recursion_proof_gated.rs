// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The proof of a recursive footprint (`#[kani::recursion]`) runs the body once from the most
//! general caller; its inner call is the footprint stub, whose gate fails inside the proof.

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
