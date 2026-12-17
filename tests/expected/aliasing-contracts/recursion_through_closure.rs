// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! An inner call made by a closure of the target's body: Kani detects the recursion through the
//! closure and replaces the call by the target's footprint stub, whose gate fails inside the
//! proof.

#[kani::footprint(if n > 0 { rd(r), wr(r) })]
#[kani::requires(n <= 1)]
#[kani::modifies(r)]
fn bump(r: &mut u8, n: u8) {
    if n > 0 {
        *r = r.wrapping_add(1);
        let again = |r: &mut u8| bump(r, n - 1);
        again(r);
    }
}

#[kani::proof_for_contract(bump)]
fn check_bump() {
    let mut x: u8 = kani::any();
    bump(&mut x, kani::any());
}
