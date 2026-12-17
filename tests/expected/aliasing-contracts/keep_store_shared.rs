// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_publish --cbmc-args --object-bits 12

//! The function stores a shared reborrow of `p` in `*out`: `stores((*out).ptr = keep_shr(p) as
//! Frozen)`, at a place of the `modifies` clause.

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
