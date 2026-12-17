// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A procedural macro crate named like Kani's macro crate, `kani_macros`, whose macro brackets a
//! block as a contract clause does, with `kani::internal::enter_contract_clause_guard`.

use proc_macro::TokenStream;

#[proc_macro]
pub fn quiet(input: TokenStream) -> TokenStream {
    format!("{{ let _bracket = kani::internal::enter_contract_clause_guard(); {input} }}")
        .parse()
        .unwrap()
}
