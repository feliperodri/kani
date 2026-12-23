// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --prove-safety-only --cbmc-args --object-bits 12

//! A footprint condition that overflows where `*p` is not 0, with `--prove-safety-only`, which
//! compiles the overflow to an assumption: the proof would check the body only where `*p` is 0,
//! and never reach its undefined behavior, so it fails as unsupported (Miri: UB in `main`).

#[cfg_attr(kani, kani::footprint(if { let v: u8 = unsafe { *p }; let _w = v + 255; true } { wr(p), wr(q) } else { wr(p), wr(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn f(p: *mut u8, q: *mut u8) {
    if unsafe { *p } != 0 {
        let x = unsafe { &mut *q };
        unsafe { *q = 1 };
        *x = 2;
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let mut b: u8 = kani::any();
    unsafe { f(&raw mut a, &raw mut b) };
}

fn main() {
    let mut a = 5u8;
    let mut b = 0u8;
    unsafe { f(&raw mut a, &raw mut b) };
}
