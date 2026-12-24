// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The custom-MIR function comes from the proc macro `cpm::misaligned_load!`; this crate enables no feature.
//! The footprint body reads a u32 through a misaligned pointer with it (Miri: UB).
#![allow(unused)]

#[repr(C, align(4))]
struct Buf([u8; 8]);

cpm::misaligned_load!();

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn read(p: *const u8) -> u8 {
    let b = Buf([0; 8]);
    let q = (&raw const b.0).cast::<u8>().wrapping_add(1).cast::<u32>();
    let v = unsafe { load(q) };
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
