// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A recursion that Kani does not detect at compile time: the harness passes a function pointer
//! to `again`, which calls the function under verification back. Inside the proof of a footprint,
//! the call through the function pointer fails closed (the harness chose the callee), and Kani's
//! contract instrumentation fails the re-entry it did not detect. The program has no undefined
//! behavior.

#[kani::footprint(rd(p))]
unsafe fn read(p: *const u8, next: Option<unsafe fn(*const u8) -> u8>) -> u8 {
    match next {
        Some(next) => unsafe { next(p) },
        None => unsafe { *p },
    }
}

unsafe fn again(p: *const u8) -> u8 {
    unsafe { read(p, None) }
}

#[kani::proof_for_contract(read)]
fn check_read() {
    let a: u8 = kani::any();
    let next: Option<unsafe fn(*const u8) -> u8> = if kani::any() { Some(again) } else { None };
    let _ = unsafe { read(&a, next) };
}
