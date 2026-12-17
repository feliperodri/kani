// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_install --cbmc-args --object-bits 12

//! The function stores its argument's own pointer, and writes through the stored copy, which it
//! loads with the tag it just stored (not a pointer that existed at the call).

struct Slot {
    ptr: *mut u8,
}

#[kani::footprint(wr(out), wr(x), stores((*out).ptr = same(x)))]
#[kani::modifies(&out.ptr, x)]
#[kani::ensures(|_| out.ptr == x)]
unsafe fn install(out: &mut Slot, x: *mut u8) {
    out.ptr = x;
    unsafe { *out.ptr = 1 };
}

#[kani::proof_for_contract(install)]
fn check_install() {
    let mut a: u8 = kani::any();
    let mut s = Slot { ptr: core::ptr::null_mut() };
    unsafe { install(&mut s, &raw mut a) };
}
