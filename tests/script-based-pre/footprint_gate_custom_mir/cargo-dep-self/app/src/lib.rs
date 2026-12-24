// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The footprint body calls `cdef::misaligned`, whose custom-MIR callee reads a u32 through a
//! misaligned pointer (Miri: UB). Neither crate enables `custom_mir`.
#![allow(unused)]

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn read(p: *const u8) -> u8 {
    unsafe { *p }.wrapping_add(cdef::misaligned())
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
