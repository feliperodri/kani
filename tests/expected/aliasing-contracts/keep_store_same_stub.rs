// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The write through `x` disables its sibling `q`: undefined behavior at the write through `q`.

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

#[kani::proof]
#[kani::stub_verified(install)]
fn caller() {
    let mut a = 0u8;
    let pa = &raw mut a;
    let q = unsafe { &mut *pa } as *mut u8;
    let x = unsafe { &mut *pa } as *mut u8;
    let mut s = Slot { ptr: q };
    unsafe { install(&mut s, x) };
    unsafe { *q = 2 };
}
