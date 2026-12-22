// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z mem-predicates -Z unstable-options --cbmc-args --object-bits 12

//! The control: memory predicates on the pointees only, which never reach past the window, and
//! every placement reached: the caller's two pointers into one allocation verify (G).

#[kani::requires(kani::mem::can_write(c) && kani::mem::can_dereference(q))]
#[kani::footprint(rd(q), wr(c))]
#[kani::modifies(c)]
unsafe fn read_then_write(c: *mut u8, q: *const u8) -> u8 {
    let v = unsafe { *q };
    unsafe { *c = 1 };
    v
}

#[kani::proof_for_contract(read_then_write)]
#[kani::pointer_harness(2)]
fn check_read_then_write() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { read_then_write(&raw mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(read_then_write)]
fn child_and_parent() {
    let mut x = 0u8;
    let q = &raw mut x;
    let c = unsafe { &mut *q } as *mut u8;
    unsafe { read_then_write(c, q) };
    unsafe { *c = 2 };
}
