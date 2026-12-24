// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A custom-MIR function marked `#[rustc_force_inline]` by this crate's own macro (which allows
//! `custom_mir`, `core_intrinsics` and `rustc_attrs`), called by the safe `misaligned`: rustc
//! copies it into `misaligned` after the UB-check passes, so `misaligned` reads a u32 through a
//! misaligned pointer without a check.
#![feature(allow_internal_unstable)]
#![allow(internal_features)]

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

pub fn misaligned() -> u8 {
    let b = Buf([0; 8]);
    let q = (&raw const b.0).cast::<u8>().wrapping_add(1).cast::<u32>();
    unsafe { load(q) as u8 }
}
