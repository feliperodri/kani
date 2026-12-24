// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint proof whose body reads a `static mut` that its footprint does not name. The static
//! is writable: a caller can hold a protected mutable reference to it that it wrote, and then the
//! body's read is undefined behavior, as Miri reports for `main`, which is that caller. The proof
//! fails.

#![allow(invalid_reference_casting, static_mut_refs, unused, clippy::all)]

static mut M: i32 = 4;

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn body(p: *const i32) -> i32 {
    unsafe { *p }.wrapping_add(unsafe { *(&raw const M) })
}

#[cfg(kani)]
#[kani::proof_for_contract(body)]
fn check_body() {
    let a: i32 = kani::any();
    let _ = unsafe { body(&raw const a) };
}

fn caller(x: &mut i32, a: *const i32) -> i32 {
    *x = 5;
    unsafe { body(a) }
}

fn main() {
    let a = 3i32;
    let _ = caller(unsafe { &mut *(&raw mut M) }, &raw const a);
}
