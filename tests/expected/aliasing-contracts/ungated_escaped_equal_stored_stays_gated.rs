// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Two pointers into a local stored in an array that an argument reaches, under a type that holds
//! no pointer (`pp: *const [usize; 2]`), and no pointer of the call points into the local. The
//! window is smaller than `pp`'s pointee, so the proof runs with the harness's own stored
//! pointers only, into two objects, and the body writes only where they are equal. The escape
//! bit keeps the gate closed (GATED) although no pointer of the call points into the local.
//! Miri: the write through the stored pointer disables `s`, and reading `s` is undefined
//! behavior.

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn f(pp: *const [usize; 2]) -> u8 {
    let a = unsafe { *(pp as *const *mut u8) };
    let b = unsafe { *(pp as *const *mut u8).add(1) };
    if a == b {
        unsafe { *a = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(4)]
fn check_f() {
    let x1: u8 = kani::any();
    let x2: u8 = kani::any();
    let cells: [*const u8; 2] = [&raw const x1, &raw const x2];
    let _ = unsafe { f(&raw const cells as *const [usize; 2]) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let cells: [*mut u8; 2] = [px, px];
    let _ = unsafe { f(&raw const cells as *const [usize; 2]) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
