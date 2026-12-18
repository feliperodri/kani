// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that assumes `false`, in a stub reached from `Option::map`: through a function
//! pointer that a closure calls, through a closure passed as a function pointer, and through a
//! closure. The body writes through a pointer derived from a shared reference (undefined behavior
//! in Miri). The stub's gate fails where it starts, before the precondition, on each path. The
//! proof fails closed: the precondition cuts every execution of the check, which then checks no
//! footprint.

#[kani::requires({ kani::assume(false); true })]
#[kani::footprint(rd(p))]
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
