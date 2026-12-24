// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint function whose body reads a `u32` through a misaligned pointer in a function written
//! in custom MIR at the optimized phase (Miri: UB in `main`). rustc runs none of its passes on such
//! a body, so it gets no check of the alignment, with UB checks on (`check.sh`).

#![feature(custom_mir, core_intrinsics)]
#![allow(unused, internal_features)]
extern crate core;
use core::intrinsics::mir::*;

#[custom_mir(dialect = "runtime", phase = "optimized")]
unsafe fn load(q: *const u32) -> u32 {
    mir! {
        {
            RET = *q;
            Return()
        }
    }
}

#[repr(C, align(4))]
struct Buf([u8; 8]);

#[cfg_attr(kani, kani::footprint(rd(p)))]
unsafe fn read(p: *const u8) -> u8 {
    let b = Buf([0; 8]);
    let q = (&raw const b.0).cast::<u8>().wrapping_add(1).cast::<u32>();
    let v = unsafe { load(q) };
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
