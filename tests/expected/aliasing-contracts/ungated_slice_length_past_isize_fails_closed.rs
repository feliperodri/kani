// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A slice reference argument whose length exceeds `isize::MAX` bytes (made by a transmute), which the body branches on:
//! the aliasing checks cannot size the reference's pointee and fail closed in the caller, before the stub's check of
//! the length would keep the stub GATED. Miri: UB (at the transmute).

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(rd(q)))]
unsafe fn g(s: &[u8], q: *mut u8) -> u8 {
    if s.len() > isize::MAX as usize {
        unsafe { *q = 9 };
    }
    0
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let a: [u8; 2] = kani::any();
    let mut b: u8 = kani::any();
    let _ = unsafe { g(&a, &raw mut b) };
}

fn caller_body() {
    let x: [u8; 2] = [0; 2];
    let s: &[u8] = unsafe {
        core::mem::transmute::<(*const u8, usize), &[u8]>((x.as_ptr(), usize::MAX / 2 + 1))
    };
    let mut y: u8 = 0;
    let py = &raw mut y;
    let r = unsafe { &*py };
    let _ = unsafe { g(s, py) };
    let _w = *r;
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
