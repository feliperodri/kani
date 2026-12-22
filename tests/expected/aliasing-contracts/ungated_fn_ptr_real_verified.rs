// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of the function pointer channels: real function pointers, stored in memory before
//! the call and passed to it, point into functions, which no place accesses. The escape bit and the
//! placement check skip them, and the caller verifies. Miri: no undefined behavior.

fn dummy() {}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn f(p: *mut u8, h: fn()) -> u8 {
    let _ = h;
    unsafe { *p }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a, dummy) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let mut cell: fn() = dummy;
    let pc = &raw mut cell;
    unsafe { *pc = dummy };
    let _ = unsafe { f(px, *pc) };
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
