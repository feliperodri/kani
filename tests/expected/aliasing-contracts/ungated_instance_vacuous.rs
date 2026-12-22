// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The proof's harness returns from `store::<u16>` with separate allocations but never reaches its
//! call of `store::<u8>`, whose body writes `*c`, which the footprint leaves out. The covers now
//! name the instantiation, and the record asks for both covers of the instantiation the stub
//! replaces.

#[kani::footprint(rd(q))]
#[kani::modifies(c)]
unsafe fn store<T: Copy>(c: *mut u8, q: *const T) -> T {
    if core::mem::size_of::<T>() == 1 {
        unsafe { *c = 1 };
    }
    unsafe { *q }
}

#[kani::proof_for_contract(store)]
fn check_store() {
    let mut a: u8 = kani::any();
    let b8: u8 = kani::any();
    let b16: u16 = kani::any();
    if kani::any() {
        unsafe { store::<u16>(&raw mut a, &b16) };
    } else {
        // No execution reaches this call.
        kani::assume(b8 < b8);
        unsafe { store::<u8>(&raw mut a, &b8) };
    }
}

#[kani::proof]
#[kani::stub_verified(store)]
fn caller() {
    let mut x = 0u8;
    let y = 5u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { store::<u8>(px, &y) };
    let _w = *s;
}
