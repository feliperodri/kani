// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof whose body reads the second element (offset 4) of a `static mut` array
//! through a pointer argument that its footprint does not name. The static is writable: a caller
//! can hold a protected mutable reference to the element that it wrote, and then the body's read
//! is undefined behavior, as Miri reports for `main`, which is that caller. The proof keeps every
//! caller's state at every byte of the static, and fails.

#![allow(static_mut_refs, clippy::all)]

static mut SA: [i32; 2] = [1, 2];

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32, q: *const i32) -> i32 {
    unsafe { *p }.wrapping_add(unsafe { *q })
}

#[cfg(kani)]
#[kani::proof_for_contract(body)]
fn check_body() {
    let elem: *const i32 = unsafe { (&raw const SA as *const i32).add(1) };
    let _ = unsafe { body(elem, elem) };
}

fn caller(x: &mut i32, p: *const i32, q: *const i32) -> i32 {
    *x = 5;
    unsafe { body(p, q) }
}

fn main() {
    let w: *mut i32 = unsafe { (&raw mut SA as *mut i32).add(1) };
    let x: &mut i32 = unsafe { &mut *w };
    let _ = caller(x, w, w);
}
