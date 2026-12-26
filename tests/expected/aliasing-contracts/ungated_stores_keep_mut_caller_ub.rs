// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `stores` keep out of the gate, with undefined behavior at the caller: the caller writes
//! through `p`, which disables the stored new borrow, then through the stored pointer. Kani reports
//! it after the stub. Miri: the write through the stored pointer is undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p), wr(out), stores((*out) = keep_mut(p))))]
#[cfg_attr(kani, kani::modifies(out))]
#[cfg_attr(kani, kani::ensures(|_r: &()| *out == p))]
unsafe fn f(p: *mut u8, out: &mut *mut u8) {
    let k: &mut u8 = unsafe { &mut *p };
    *out = k as *mut u8;
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut x: u8 = kani::any();
    let mut o: *mut u8 = std::ptr::null_mut();
    unsafe { f(&raw mut x, &mut o) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let mut o: *mut u8 = std::ptr::null_mut();
    unsafe { f(p, &mut o) };
    unsafe { *p = 3 };
    unsafe { *o = 2 };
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
