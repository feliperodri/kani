// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A local macro marked `#[allow_internal_unstable(custom_mir, core_intrinsics)]` writes a function
//! in custom MIR (the expansion of `mir!`, written out) in a crate that does not enable
//! `custom_mir`; the function reads a `u32` through a misaligned pointer (Miri: UB in `main`).
//! rustc runs none of its passes on custom MIR, so the function gets no check of the alignment
//! (`check.sh`).

#![feature(allow_internal_unstable)]
#![allow(unused, internal_features)]
extern crate core;

#[allow_internal_unstable(custom_mir, core_intrinsics)]
macro_rules! misaligned_load {
    ($name:ident) => {
        #[custom_mir(dialect = "runtime", phase = "optimized")]
        unsafe fn $name(q: *const u32) -> u32 {
            {
                {
                    #[allow(non_snake_case)]
                    let RET;
                    {
                        {
                            {
                                RET = *q;
                                ::core::intrinsics::mir::Return()
                            };
                            RET
                        }
                    }
                }
            }
        }
    };
}

misaligned_load!(load);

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
