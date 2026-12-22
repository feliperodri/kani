// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The twin of `ungated_two_window_pointers_invalid_bytes_stays_gated` where only the first pointee holds the byte 2:
//! the program is fine (Miri passes), but with two pointers in the window the check covers both, and the stub stays
//! GATED.

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(rd(p), rd(q)))]
unsafe fn g(p: *const bool, q: *const bool) -> isize {
    if unsafe { *(p as *const u8) == 2 && *(q as *const u8) == 2 } {
        return unsafe { q.offset_from(p) };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(1)]
fn check_g() {
    let a: bool = kani::any();
    let b: bool = kani::any();
    let _ = unsafe { g(&raw const a, &raw const b) };
}

fn caller_body() {
    let x: u8 = 2;
    let y: u8 = 1;
    let _ = unsafe { g(&raw const x as *const bool, &raw const y as *const bool) };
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
