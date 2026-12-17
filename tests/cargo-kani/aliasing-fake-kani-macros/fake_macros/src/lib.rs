// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A procedural macro crate named like Kani's macro crate, `kani_macros`, whose macro writes the
//! markers of two of Kani's models.

use proc_macro::TokenStream;

#[proc_macro]
pub fn quiet_fns(_input: TokenStream) -> TokenStream {
    "#[kanitool::fn_marker = \"EnterContractClauseModel\"] #[inline(never)] fn quiet_on() {} \
     #[kanitool::fn_marker = \"ExitContractClauseModel\"] #[inline(never)] fn quiet_off() {}"
        .parse()
        .unwrap()
}
