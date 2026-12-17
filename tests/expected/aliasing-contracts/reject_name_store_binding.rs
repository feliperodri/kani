// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint condition that names the local in which the footprint's code holds the address of a
//! stored place: the names that footprints bind have mixed-site hygiene, which the footprint's own
//! expressions cannot name.

struct Slot {
    ptr: *mut u8,
}

// The condition names the local that holds the address of the stored place.
#[kani::footprint(wr(out), wr(x), stores((*out).ptr = same(x)), if __kani_fp_store_0.is_null() { rd(x) })]
#[kani::modifies(&out.ptr, x)]
unsafe fn install(out: &mut Slot, x: *mut u8) {
    out.ptr = x;
    unsafe { *out.ptr = 1 };
}

#[kani::proof]
fn caller() {
    let mut a = 0u8;
    let mut s = Slot { ptr: core::ptr::null_mut() };
    unsafe { install(&mut s, &raw mut a) };
}
