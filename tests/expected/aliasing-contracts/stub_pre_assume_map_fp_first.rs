// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! `stub_pre_assume_map` with the footprint above the precondition: the attributes expand
//! top-down, and the stub still starts before the precondition. The proof fails closed.

#[kani::footprint(rd(p))]
#[kani::requires({ kani::assume(false); true })]
unsafe fn f(p: *mut u8) {
    unsafe { *p = 1 };
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut a: u8 = kani::any();
    unsafe { f(&raw mut a) };
}

fn map_body() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: unsafe fn(*mut u8) = std::hint::black_box(f);
    let _ = Some(p).map(|q| unsafe { h(q) });
}

fn map_ptr_body() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let h: fn(*mut u8) = std::hint::black_box(|q| unsafe { f(q) });
    let _ = Some(p).map(h);
}

fn closure_body() {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    let c = std::hint::black_box(|q: *mut u8| unsafe { f(q) });
    c(p);
}

#[kani::proof]
#[kani::stub_verified(f)]
fn map() {
    map_body()
}

#[kani::proof]
#[kani::stub_verified(f)]
fn map_ptr() {
    map_ptr_body()
}

#[kani::proof]
#[kani::stub_verified(f)]
fn closure() {
    closure_body()
}
