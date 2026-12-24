// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A control for `force_inline.rs`: the same forced inlining of a plain function, whose own MIR has
//! rustc's check of the alignment, which inlining copies into `read`, so the proof finds the
//! misaligned read (Miri: UB in `main`, `check.sh`).

#![feature(allow_internal_unstable)]
#![allow(unused, internal_features)]
extern crate core;

#[repr(C, align(4))]
struct Buf([u8; 8]);

/// A pointer to a u32 one byte into an aligned buffer: misaligned.
fn misaligned_ptr(b: &Buf) -> *const u32 {
    (&raw const b.0).cast::<u8>().wrapping_add(1).cast::<u32>()
}

#[allow_internal_unstable(rustc_attrs)]
macro_rules! plain_load {
    ($name:ident) => {
        #[rustc_force_inline]
        unsafe fn $name(q: *const u32) -> u32 {
            unsafe { *q }
        }
    };
}

plain_load!(load);

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn read(p: *const u8) -> u8 {
    let b = Buf([0; 8]);
    let v = unsafe { load(misaligned_ptr(&b)) };
    unsafe { *p }.wrapping_add(v as u8)
}

#[cfg(kani)]
#[kani::proof_for_contract(read)]
#[kani::pointer_harness(1)]
fn check_read() {
    let a: u8 = kani::any();
    unsafe { read(&a) };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(read)]
fn caller() {
    let a: u8 = 1;
    let _ = unsafe { read(&a) };
}

fn main() {
    let a = 1u8;
    let _ = unsafe { read(&a) };
}
