// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z quantifiers -Z unstable-options

//! As `alias_in_forall`, with `exists!`: an error.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[kani::proof]
fn alias_in_exists() {
    let n: u8 = kani::any();
    let mut x = 0u8;
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    *r = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::exists!(|_j in (0, 1)| kani::alias::usable_wr(&r)))]
    #[kani::loop_modifies(&i, q)]
    while i < n {
        unsafe { *q = 5 };
        i += 1;
    }
    let _ = &r;
}
