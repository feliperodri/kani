// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint function whose body reads through a shared reborrow after a write through its
//! parent (Miri: UB in `main`, Tree Borrows). Kani checks the MIR before rustc's optimizations,
//! which remove reborrows (`check.sh`).

#![allow(unused)]

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn read(p: *const u8) -> u8 {
    let mut x = 0u8;
    let px = &raw mut x;
    let r = unsafe { &*px };
    unsafe { *px = 1 };
    let v = *r;
    unsafe { *p }.wrapping_add(v)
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
