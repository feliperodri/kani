// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `bool` field of a struct as the `modifies` target: the body writes the byte 2 into it, which
//! the caller reads back as a byte and, where it is 2, writes through a stale `&mut`. The havoc of
//! the field never leaves the byte 2, so the stub stays GATED. Miri: the write through the stale
//! reference is undefined behavior.

struct S {
    n: u8,
    flag: bool,
}

#[cfg_attr(kani, kani::modifies(&raw mut (*s).flag))]
#[cfg_attr(kani, kani::footprint(wr(s)))]
unsafe fn g(s: *mut S) {
    let f = unsafe { &raw mut (*s).flag };
    unsafe { (f as *mut u8).write(2) };
}

#[cfg(kani)]
#[kani::proof_for_contract(g)]
#[kani::pointer_harness(2)]
fn check_g() {
    let mut a = S { n: kani::any(), flag: kani::any() };
    unsafe { g(&raw mut a) };
}

fn caller_body() {
    let mut b = S { n: 1, flag: false };
    let mut x: u8 = 0;
    let px = &raw mut x;
    let r = unsafe { &mut *px };
    unsafe { g(&raw mut b) };
    let byte = unsafe { *((&raw const b.flag) as *const u8) };
    if byte == 2 && b.n == 1 {
        unsafe { *px = 1 };
        *r = 2;
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(g)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
