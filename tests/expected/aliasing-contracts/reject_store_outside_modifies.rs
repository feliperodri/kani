// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The stub havocs the `modifies` targets, then stores the kept tag at the place: a place outside
//! them would keep the caller's pointer value with the kept tag.

struct Slot {
    ptr: *mut u8,
}

#[kani::footprint(rd(p), stores((*out).ptr = same(p)))]
#[kani::modifies(p)]
unsafe fn publish(out: &mut Slot, p: *mut u8) {
    out.ptr = p;
}

#[kani::proof_for_contract(publish)]
fn check_publish() {
    let mut a: u8 = kani::any();
    let mut s = Slot { ptr: core::ptr::null_mut() };
    unsafe { publish(&mut s, &raw mut a) };
}
