// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The vacuous proof of `ungated_vacuous_proof`, with covers of the harness's own whose
//! descriptions are those of the footprint covers. The footprint covers have a property class of
//! their own, which `kani::cover!` cannot produce, and the record looks at that class only. The
//! proof itself fails as vacuous: no execution reaches the contract check.

#[kani::footprint(rd(q))]
#[kani::modifies(c)]
unsafe fn store_wrong(c: *mut u8, q: *const u8) -> u8 {
    unsafe { *c = 1 };
    unsafe { *q }
}

#[kani::proof_for_contract(store_wrong)]
fn check_store_wrong() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    kani::cover!(true, "aliasing footprints: the proof returns from the call of `store_wrong`");
    kani::cover!(
        true,
        "aliasing footprints: the proof returns from a call with each pointer argument alone in          its allocation of `store_wrong`"
    );
    // No execution reaches the call.
    kani::assume(a < b && b < a);
    unsafe { store_wrong(&raw mut a, &b as *const u8) };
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
