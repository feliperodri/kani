// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The footprint gate in the check of a contract that permits a panic, with the stub's `panics_if`
//! after its `footprint`. `check_h` checks `h` (`panics_if(v > 3)`) with `g`'s footprint stub.
//! Where `v > 3`, `h` disables `p2` and calls `g`, whose body writes through `p2` before it panics.
//! The stub panics on its own `panics_if`, a permitted panic, which would end the execution before
//! the gate's check of the call: the gate fails where the stub starts instead (Miri: UB at
//! `*p = 7`, the write through `p2`).

#[cfg_attr(kani, kani::footprint(wr(p)))]
#[cfg_attr(kani, kani::modifies(p))]
#[cfg_attr(kani, kani::panics_if(v > 3))]
unsafe fn g(p: *mut u8, v: u8) {
    if v > 3 {
        unsafe { *p = 7 };
        panic!("g");
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(16)]
fn check_g() {
    let mut a: u8 = kani::any();
    unsafe { g(&raw mut a, kani::any()) };
}

#[cfg_attr(kani, kani::panics_if(v > 3))]
fn h(v: u8) {
    let mut x = 0u8;
    let px = &raw mut x;
    let r = unsafe { &mut *px };
    let p2 = r as *mut u8;
    if v > 3 {
        unsafe { *px = 5 };
    }
    unsafe { g(p2, v) };
}

#[cfg(kani)]
#[kani::proof_for_contract(h)]
#[kani::stub_verified(g)]
fn check_h() {
    h(kani::any())
}

fn main() {
    let _ = std::panic::catch_unwind(|| h(7));
}
