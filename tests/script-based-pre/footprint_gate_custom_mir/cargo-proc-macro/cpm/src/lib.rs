// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A function-like proc macro that allows `custom_mir` and `core_intrinsics` and writes a function in custom MIR
//! (the expansion of `mir!`, written out), with call-site spans.
#![feature(allow_internal_unstable)]
extern crate proc_macro;
use proc_macro::TokenStream;

#[proc_macro]
#[allow_internal_unstable(custom_mir, core_intrinsics)]
pub fn misaligned_load(_input: TokenStream) -> TokenStream {
    r#"
        #[custom_mir(dialect = "runtime", phase = "optimized")]
        unsafe fn load(q: *const u32) -> u32 {
            {
                ;
                {
                    #[allow(non_snake_case)]
                    let RET;
                    ;
                    { { { RET = *q; ; ::core::intrinsics::mir::Return() }; RET } }
                }
            }
        }
    "#
    .parse()
    .unwrap()
}
