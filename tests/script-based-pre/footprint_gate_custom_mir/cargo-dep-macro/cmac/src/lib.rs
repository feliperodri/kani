// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Exports a macro that writes a function in custom MIR (the expansion of `mir!`, written out); the
//! macro allows `custom_mir` and `core_intrinsics`, so neither this crate nor its users enable
//! `custom_mir`.
#![feature(allow_internal_unstable)]

#[macro_export]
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
