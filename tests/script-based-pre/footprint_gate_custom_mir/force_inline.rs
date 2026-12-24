// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The local macro of `macro.rs` also marks its custom-MIR function `#[rustc_force_inline]` (the
//! macro allows `rustc_attrs` too). rustc's forced inlining runs after its UB-check passes and at
//! every MIR level, so it copies the custom body, a misaligned read, into `read` with no check, and
//! `load` is never called (Miri: UB in `main`, `check.sh`).

#![feature(allow_internal_unstable)]
#![allow(unused, internal_features)]
extern crate core;

#[allow_internal_unstable(custom_mir, core_intrinsics, rustc_attrs)]
macro_rules! misaligned_load {
    ($name:ident) => {
        #[rustc_force_inline]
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
