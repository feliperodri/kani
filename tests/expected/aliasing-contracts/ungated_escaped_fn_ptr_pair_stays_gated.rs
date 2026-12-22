// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! Two pointers into a local stored as `[fn(); 2]` in memory that an erased argument reaches; the
//! body writes where they are equal, which the proof's own function pointers never are. The escape
//! bit sees them (GATED). Miri: the write disables `s`, and reading `s` is undefined behavior.

fn d1() {}
fn d2() {}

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
    let cells: [fn(); 2] = [d1, d2];
    let _ = unsafe { f(&raw const cells as *const [usize; 2]) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let h: fn() = unsafe { std::mem::transmute::<*mut u8, fn()>(px) };
    let cells: [fn(); 2] = [h, h];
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
