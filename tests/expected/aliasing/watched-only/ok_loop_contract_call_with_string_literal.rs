// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract calls a function that is passed a string literal: the root tag of the
//! literal's allocation is a root that only reads, not every root, and the loop's reads through a
//! slice verify.
//! Watched-tag monitor only: with the tag-table monitor, the loop invariant's captures fail their
//! pointer checks in this harness.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn check_str(c: bool, msg: &'static str) {
    if !c {
        panic!("{}", msg);
    }
}

#[kani::proof]
fn ok_loop_contract_call_with_string_literal() {
    let a = [1u8, 2, 3, 4];
    let content: &[u8] = &a[..];
    let n = 4;
    let mut i: usize = 0;
    #[kani::loop_invariant(i <= n)]
    while i < n {
        check_str(content[i] != 0, "nonzero");
        i += 1;
    }
}
