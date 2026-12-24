// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint function whose body transmutes 2 into an enum whose variants are 0 and 1 (Miri: UB
//! in `main`, an invalid discriminant). Kani finds it through the check of an enum's discriminant
//! that rustc inserts only when its UB checks run (`check.sh`).

#![allow(unused)]

#[derive(Clone, Copy)]
#[repr(u8)]
enum E {
    A = 0,
    B = 1,
}

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn read(p: *const u8) -> u8 {
    let raw: u8 = core::hint::black_box(2);
    let e: E = unsafe { core::mem::transmute::<u8, E>(raw) };
    unsafe { *p }.wrapping_add(e as u8)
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
