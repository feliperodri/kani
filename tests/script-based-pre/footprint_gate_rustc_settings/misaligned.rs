// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint function whose body reads a `u32` through a misaligned pointer into a local buffer
//! (Miri: UB in `main`). Kani finds it through the check of a raw pointer's alignment that rustc
//! inserts only when its UB checks are on (`check.sh`).

#![allow(unused)]

#[repr(C, align(4))]
struct Buf([u8; 8]);

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn read(p: *const u8) -> u8 {
    let b = Buf([0; 8]);
    let q = (&raw const b.0).cast::<u8>().wrapping_add(1).cast::<u32>();
    let v = unsafe { *q };
    unsafe { *p }.wrapping_add(v as u8)
}

#[cfg(kani)]
#[kani::proof_for_contract(read)]
#[kani::pointer_harness(1)]
fn check_read() {
    let a: u8 = kani::any();
    unsafe { read(&a) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(read)]
fn caller() {
    let a: u8 = 1;
    let _ = unsafe { read(&a) };
}

fn main() {
    let a = 1u8;
    let _ = unsafe { read(&a) };
}
