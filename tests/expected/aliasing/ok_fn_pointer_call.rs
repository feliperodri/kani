// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A call through a function pointer passes the tags of its pointer arguments: the read in the
//! callee is a read through a child of `&v`'s tag.

fn read(x: &u8) -> u8 {
    *x
}

#[kani::proof]
fn ok_fn_pointer_call() {
    let v = 5u8;
    let f: fn(&u8) -> u8 = read;
    assert!(f(&v) == 5);
}
