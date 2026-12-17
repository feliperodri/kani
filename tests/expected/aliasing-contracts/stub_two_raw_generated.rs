// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! With the generated pointer harness, the proof covers every placement of the two pointers within
//! 2 bytes, and the stub is used: no undefined behavior (the read through the parent comes before
//! the write through the child), so the result is GATED.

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
