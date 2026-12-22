// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Two harnesses with one name: the proof record identifies the footprint's proof by its mangled
//! name, so the passing harness of the same name does not stand for the failing proof.

#[kani::footprint(rd(q))]
#[kani::modifies(c)]
unsafe fn store_wrong(c: *mut u8, q: *const u8) -> u8 {
    unsafe { *c = 1 };
    unsafe { *q }
}

#[allow(dead_code)]
fn harnesses() {
    {
        // An unrelated harness with the same name, which verifies.
        #[kani::proof]
        fn check() {
            let v: u8 = kani::any();
            assert!(v == v);
        }
    }
    {
        // The proof of the footprint, which fails: the footprint leaves out the write.
        #[kani::proof_for_contract(store_wrong)]
        fn check() {
            let mut a: u8 = kani::any();
            let b: u8 = kani::any();
            unsafe { store_wrong(&raw mut a, &b as *const u8) };
        }
    }
}

#[kani::proof]
#[kani::stub_verified(store_wrong)]
fn caller() {
    let mut x = 0u8;
    let y = 5u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    let _v = unsafe { store_wrong(px, &y as *const u8) };
    let _w = *s;
}
