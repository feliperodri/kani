// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z uninit-checks -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! In the ungated mode with initialization checks, no footprint stub passes its gate (a caller may
//! leave uninitialized bytes in an input that the proof's harness initialized), so the gate of a
//! recursive footprint lifts nothing there; Kani's initialization checks reject recursion
//! altogether, before the gate.

#[kani::footprint(if n > 0 { rd(r), wr(r) })]
#[kani::requires(n <= 1)]
#[kani::modifies(r)]
fn count(r: &mut u8, n: u8) {
    if n > 0 {
        *r = r.wrapping_add(1);
        count(r, n - 1);
    }
}

#[kani::proof_for_contract(count)]
#[kani::pointer_harness(1)]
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
