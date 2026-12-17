// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The control of `aliasing-fake-macros-guard`: the same macro without the bracket.

use proc_macro::TokenStream;

#[proc_macro]
pub fn quiet(input: TokenStream) -> TokenStream {
    format!("{{ {input} }}").parse().unwrap()
}
