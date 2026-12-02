// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts

//! The control of `ub_never_generic_closure`: the closure writes through a pointer derived from
//! a mutable reference, which Tree Borrows allows.

#![feature(never_type)]
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn ok_never_generic_closure() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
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
