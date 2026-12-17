// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The caller writes through the stored pointer, a Frozen tag: the stub stores the kept tag in the
//! place's shadow memory, after the value havoc, and reports the write.

struct Slot {
    ptr: *mut u8,
}

#[kani::footprint(rd(p), wr(out), stores((*out).ptr = keep_shr(p) as Frozen))]
#[kani::modifies(&out.ptr)]
#[kani::ensures(|_| out.ptr == p)]
unsafe fn publish(out: &mut Slot, p: *mut u8) {
    let r: &u8 = unsafe { &*p };
    out.ptr = r as *const u8 as *mut u8;
}

#[kani::proof_for_contract(publish)]
fn check_publish() {
    let mut a: u8 = kani::any();
    let mut s = Slot { ptr: core::ptr::null_mut() };
    unsafe { publish(&mut s, &raw mut a) };
}

#[kani::proof]
#[kani::stub_verified(publish)]
fn caller() {
    let mut a = 0u8;
    let mut s = Slot { ptr: core::ptr::null_mut() };
    unsafe { publish(&mut s, &raw mut a) };
    unsafe { *s.ptr = 1 };
}
