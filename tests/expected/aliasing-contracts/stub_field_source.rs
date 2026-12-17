// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

pub struct Slot {
    pub ptr: *mut u8,
}

#[kani::footprint(wr(s.ptr))]
#[kani::modifies(s.ptr)]
unsafe fn store(s: Slot) {
    unsafe { *s.ptr = 4 };
}

#[kani::proof_for_contract(store)]
fn check_store() {
    let mut x: u8 = kani::any();
    unsafe { store(Slot { ptr: &raw mut x }) };
}

#[kani::proof]
#[kani::stub_verified(store)]
fn stale_shared() {
    let mut x = 0u8;
    let p = &raw mut x;
    let s = unsafe { &*p };
    unsafe { store(Slot { ptr: p }) };
    let _v = *s;
}
