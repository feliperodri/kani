// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The proof of a generic function's footprint at `get::<u8>`, whose body calls `get::<u16>`:
//! another instance, which Kani does not replace by the contract (it is not a re-entry of the
//! instance under verification), so its body would run inside the proof, where the checks follow
//! the body only at the top-level call. The inner call fails closed. The program has no undefined
//! behavior.

#[kani::footprint(rd(p))]
unsafe fn get<T: Copy>(p: *const T, again: bool) -> u8 {
    if again {
        let x = 7u16;
        unsafe { get::<u16>(&x, false) }
    } else {
        unsafe { *(p as *const u8) }
    }
}

#[kani::proof_for_contract(get)]
fn check_get() {
    let a: u8 = kani::any();
    let _ = unsafe { get::<u8>(&a, kani::any()) };
}
