// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A public custom-MIR function marked `#[rustc_force_inline]` by this crate's own macro: rustc
//! inlines it into its callers in other crates too.
#![feature(allow_internal_unstable)]
#![allow(internal_features)]

#[allow_internal_unstable(custom_mir, core_intrinsics, rustc_attrs)]
macro_rules! misaligned_load {
    ($name:ident) => {
        #[rustc_force_inline]
        #[custom_mir(dialect = "runtime", phase = "optimized")]
        pub unsafe fn $name(q: *const u32) -> u32 {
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
