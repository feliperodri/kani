// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop writes through a raw pointer to one local and reads through a reference to another. The
//! write can only reach the first local, so the reference to the second one stays usable: the
//! loop's roots count a tag only for the allocation of the pointers that have it.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::proof)]
fn ok_loop_root_write_other_local() {
    let mut x = 0u8;
    let y = 5u8;
    let s = &y;
    let p = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 3))]
    #[cfg_attr(kani, kani::loop_modifies(&i, &x))]
    while i < 3 {
        unsafe { *p = 1 };
        let _v = *s;
        i += 1;
    }
    let _w = *s;
}

fn main() {
    ok_loop_root_write_other_local()
}
