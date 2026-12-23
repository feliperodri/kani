// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The body twin of `ungated_permitted_panic_stub_footprint_first`: `check_h` without the stub runs
//! `g`'s body, whose write through the disabled `p2` is reported (Miri: UB at `*p = 7`).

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
fn check_h() {
    h(kani::any())
}

fn main() {
    let _ = std::panic::catch_unwind(|| h(7));
}
