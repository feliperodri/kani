// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `stub_pre_panic_should_panic` with the footprint above the precondition: the attributes expand
//! top-down, and the stub still starts before the precondition, which panics. The footprint is
//! right and its proof verifies; the program evaluates no precondition, and the body writes
//! through a pointer derived from a shared reference (undefined behavior in Miri). The stub's gate
//! fails where it starts, through a function pointer and through a direct call.

fn check_small(v: u8) -> bool {
    if v > 3 {
        panic!("big");
    }
    true
}

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
#[kani::requires(check_small(v))]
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

fn body() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: unsafe fn(*mut u8, u8) = std::hint::black_box(f);
    unsafe { h(p, 7) };
}

fn direct_body() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    unsafe { f(p, 7) };
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub_verified(f)]
fn caller() {
    body()
}

#[kani::proof]
#[kani::should_panic]
#[kani::stub_verified(f)]
fn caller_direct() {
    direct_body()
}
