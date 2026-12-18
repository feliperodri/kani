// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A generic function with a true footprint whose body calls a method of its type parameter's
//! trait. Not recursive: the proof verifies.

trait Rd {
    unsafe fn rd(p: *const u8) -> u8;
}
struct A;
impl Rd for A {
    unsafe fn rd(p: *const u8) -> u8 {
        unsafe { *p }
    }
}

#[kani::footprint(rd(p))]
unsafe fn get<T: Rd>(p: *const u8) -> u8 {
    unsafe { T::rd(p) }
}

mod proofs {
    use super::*;
    #[kani::proof_for_contract(get)]
    fn check_get() {
        let x: u8 = kani::any();
        let _ = unsafe { get::<A>(&raw const x) };
    }
}
