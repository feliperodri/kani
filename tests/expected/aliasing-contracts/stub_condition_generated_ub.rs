// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

#[kani::footprint(wr(c), if b { rd(q) })]
#[kani::modifies(c)]
unsafe fn maybe_read(c: *mut u8, q: *const u8, b: bool) -> u8 {
    unsafe { *c = 1 };
    if b { unsafe { *q } } else { 0 }
}

#[kani::proof_for_contract(maybe_read)]
#[kani::pointer_harness(2)]
fn check_generated() {
    let mut a: u8 = kani::any();
    let y: u8 = kani::any();
    unsafe { maybe_read(&raw mut a, &y as *const u8, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(maybe_read)]
fn child_and_parent() {
    let mut x = 0u8;
    let q = &raw mut x;
    let c = unsafe { &mut *q } as *mut u8;
    let _v = unsafe { maybe_read(c, q, true) };
    unsafe { *c = 2 };
}
