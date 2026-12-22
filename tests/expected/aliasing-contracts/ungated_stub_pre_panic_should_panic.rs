// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! As `stub_pre_panic_should_panic`, in the ungated mode: in a unit whose harness expects a panic,
//! no stub passes its gate, which fails where the stub starts, before the precondition that
//! panics.

fn check_small(v: u8) -> bool {
    if v > 3 {
        panic!("big");
    }
    true
}

#[kani::requires(check_small(v))]
#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn f(p: *mut u8, v: u8) {
    unsafe { *p = v };
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    let v: u8 = kani::any();
    kani::assume(v <= 3);
    unsafe { f(&raw mut a, v) };
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub_verified(f)]
fn caller() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: unsafe fn(*mut u8, u8) = std::hint::black_box(f);
    unsafe { h(p, 7) };
}
