// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A function that returns an `Option<u8>` with the tag 2, built through a cast pointer: the caller's exhaustive match
//! would reach its unreachable arm with the body, which a default check reports. The proof checks the result's value
//! and fails, so the stub stays GATED. Miri: UB.

use std::mem::MaybeUninit;

#[cfg_attr(kani, kani::requires(true))]
#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn h(p: *const u8) -> Option<u8> {
    let v = unsafe { *p };
    let mut m = MaybeUninit::<Option<u8>>::uninit();
    let q = m.as_mut_ptr() as *mut u8;
    unsafe { q.write(2) };
    unsafe { q.add(1).write(v) };
    unsafe { m.assume_init() }
}

#[cfg(kani)]
#[kani::proof_for_contract(h)]
#[kani::pointer_harness(1)]
fn check_h() {
    let a: u8 = kani::any();
    let _ = unsafe { h(&raw const a) };
}

fn caller_body() -> u8 {
    let x: u8 = 5;
    let r = unsafe { h(&raw const x) };
    match r {
        Some(v) => v,
        None => 7,
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(h)]
fn caller() {
    let _ = caller_body();
}

fn main() {
    let _ = caller_body();
}
