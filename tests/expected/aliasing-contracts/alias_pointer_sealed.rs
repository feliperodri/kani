// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! `kani::alias::AliasPointer` is sealed: a user type cannot implement it, so no implementation
//! can give a predicate a range that describes no byte (`ELEM = 0`), which would make it check
//! nothing.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

struct W<'a>(&'a mut u8);

impl<'a> kani::alias::AliasPointer for W<'a> {
    const RANGED: bool = true;
    const ELEM: usize = 0;
    const SLICE: bool = false;
}

#[kani::proof]
fn user_impl() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let w = W(&mut x);
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_rd(&w))]
    #[kani::loop_modifies(&i)]
    while i < n {
        i += 1;
    }
    *w.0 = 1;
}
