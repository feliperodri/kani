// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! One pointer passed as two arguments is two sources: a hand-written proof never placed them at
//! one byte, so the stub fails closed (it counts sources, not tags).

#[kani::footprint(wr(p), wr(q), wr(p))]
#[kani::modifies(p, q)]
unsafe fn write_twice(p: *mut u8, q: *mut u8) {
    unsafe { *p = 1 };
    unsafe { *q = 2 };
    unsafe { *p = 3 };
}

#[kani::proof_for_contract(write_twice)]
fn check_write_twice() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { write_twice(&raw mut a, &raw mut b) };
}

#[kani::proof]
#[kani::stub_verified(write_twice)]
fn same_pointer() {
    let mut x = 0u8;
    let p = &raw mut x;
    unsafe { write_twice(p, p) };
}
