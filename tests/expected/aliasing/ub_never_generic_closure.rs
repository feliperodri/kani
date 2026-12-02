// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts

//! `Option::map_or_else::<!, _, _>` returns `!` only because its type parameter is `!`: it
//! runs the closure it is given, so the checks must not treat it as a function that can only
//! panic. The closure writes through a pointer derived from a shared reference, then loops
//! forever; the loop's contract lets the path end without any other failure, so missing the
//! write would verify the harness.

#![feature(never_type)]
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#![allow(invalid_reference_casting)]

#[kani::proof]
fn ub_never_generic_closure() {
    let x = 0u8;
    let r = &x;
    let p = r as *const u8 as *mut u8;
    let o: Option<u8> = None;
    o.map_or_else::<!, _, _>(
        || {
            unsafe { *p = 1 };
            let mut i: u8 = 0;
            #[kani::loop_invariant(i <= 1)]
            loop {
                i = 1 - i;
            }
        },
        |_| loop {},
    )
}
