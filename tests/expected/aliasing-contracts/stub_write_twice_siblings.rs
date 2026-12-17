// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! Two sibling reborrows: the write through `q` disables `p`, and the third write is undefined
//! behavior.

#[kani::footprint(wr(p), wr(q), wr(p))]
#[kani::modifies(p, q)]
unsafe fn write_twice(p: *mut u8, q: *mut u8) {
    unsafe { *p = 1 };
    unsafe { *q = 2 };
    unsafe { *p = 3 };
}

#[kani::proof_for_contract(write_twice)]
#[kani::pointer_harness(1)]
fn check_write_twice() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { write_twice(&raw mut a, &raw mut b) };
}

#[kani::proof]
#[kani::stub_verified(write_twice)]
fn siblings() {
    let mut x = 0u8;
    let base = &raw mut x;
    let p = unsafe { &mut *base } as *mut u8;
    let q = unsafe { &mut *base } as *mut u8;
    unsafe { write_twice(p, q) };
}
