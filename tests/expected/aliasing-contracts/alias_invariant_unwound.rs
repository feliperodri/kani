// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop with a `kani::alias` invariant that CBMC unwinds instead of abstracting it with its
//! contract: CBMC's contract instrumentation does not instrument a function whose name starts with
//! `__VERIFIER_`. The first iteration disables `r`, and the second reads through it (Miri: UB
//! there). The checks check the clauses where every iteration ends, the first included, so the
//! second head's assumption is checked on its path: the check after the first iteration fails.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

#[unsafe(export_name = "__VERIFIER_alias_unwound_body")]
fn body(n: u8) {
    let mut x = 0u8;
    let q = &raw mut x;
    let r = unsafe { &mut *q };
    *r = 1;
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= n && kani::alias::usable_rd(&r))]
    #[kani::loop_modifies(&i, q)]
    while i < n {
        let _v = *r;
        if i == 0 {
            unsafe { *q = 5 };
        }
        i += 1;
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn unwound_loop() {
    let n: u8 = kani::any();
    kani::assume(n <= 3);
    body(n);
}
