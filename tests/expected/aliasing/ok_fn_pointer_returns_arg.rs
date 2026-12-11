// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A call through a function pointer passes the tag of its pointer argument and returns the tag
//! of the pointer it returns: the write through the returned reference is a write through a
//! child of `r`'s tag.

fn id(x: &mut u8) -> &mut u8 {
    x
}

#[kani::proof]
fn ok_fn_pointer_returns_arg() {
    let mut v = 5u8;
    let f: fn(&mut u8) -> &mut u8 = id;
    let r = f(&mut v);
    *r = 6;
    assert!(v == 6);
}
