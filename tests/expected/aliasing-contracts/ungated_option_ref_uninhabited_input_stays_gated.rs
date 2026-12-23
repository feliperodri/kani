// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A stub input whose type can hold a reference to an uninhabited type, `[Option<&Void>; 0]`: no
//! such reference is a value, although the valid-value predicate holds for any non-null one, so
//! the type is not one whose values the gate can tell, and the stub stays gated. The array has no
//! element, so no pointer path keeps the stub gated first; its control, with `Option<&u8>`,
//! verifies (Miri: no UB).

pub enum Void {}

#[cfg_attr(kani, kani::footprint(rd(q)))]
unsafe fn g(x: [Option<&Void>; 0], q: *mut u8) -> u8 {
    let _ = x;
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let mut b: u8 = kani::any();
    let _ = unsafe { g([], &raw mut b) };
}

fn caller_body() {
    let mut y: u8 = 0;
    let py = &raw mut y;
    let s = unsafe { &*py };
    let _ = unsafe { g([], py) };
    let _w = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
