// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The custom-MIR function of `footprint_gate_rustc_settings/custom_mir.rs`, in a dependency that
//! enables `custom_mir`: the dependency's compilation must fail.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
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

pub fn misaligned() -> u8 {
    let b = Buf([0; 8]);
    let q = (&raw const b.0).cast::<u8>().wrapping_add(1).cast::<u32>();
    unsafe { load(q) as u8 }
}
