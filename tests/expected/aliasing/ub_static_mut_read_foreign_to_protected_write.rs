// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A caller holds a protected mutable reference to a `static mut`, writes through it, and calls a
//! function that reads the static directly: the read is foreign to the protected reference, which
//! it would make unusable while the caller runs, so it is undefined behavior (Miri: UB, "protected
//! tags must never be Disabled"). This is the caller that a footprint proof of such a function
//! considers when its footprint does not name the static.

#![allow(static_mut_refs)]

static mut M: i32 = 4;

unsafe fn body(p: *const i32) -> i32 {
    unsafe { *p }.wrapping_add(unsafe { *(&raw const M) })
}

fn caller(x: &mut i32, a: *const i32) -> i32 {
    *x = 5;
    unsafe { body(a) }
}

#[cfg_attr(kani, kani::proof)]
fn main() {
    let a = 3i32;
    let _ = caller(unsafe { &mut *(&raw mut M) }, &raw const a);
}
