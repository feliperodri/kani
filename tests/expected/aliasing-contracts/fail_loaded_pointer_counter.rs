// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_tick --cbmc-args --object-bits 12

//! A write through a pointer loaded from a field of a referenced struct: its bits are unknown too.

struct Counter {
    p: *mut u8,
}

#[kani::footprint(rd(c))]
#[kani::modifies(c.p)]
unsafe fn tick(c: &mut Counter) {
    unsafe { *c.p = 1 };
}

#[kani::proof_for_contract(tick)]
fn check_tick() {
    let mut x: u8 = kani::any();
    let mut c = Counter { p: &raw mut x };
    unsafe { tick(&mut c) };
}
