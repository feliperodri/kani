// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_drop_leaked_pointer_after_assign`: assigning a local whose type has no `Drop`
//! impl outside the standard library drops its old value in place, and the program goes on using
//! the local. Nothing keeps a pointer from the drop, and the checks verify the program.

struct S {
    b: Box<u8>,
    v: Vec<u16>,
}

#[cfg_attr(kani, kani::proof)]
fn ok_drop_no_user_impl_assign() {
    let mut x = S { b: Box::new(1), v: Vec::new() };
    x = S { b: Box::new(2), v: Vec::new() };
    *x.b += 1;
    assert!(*x.b == 3 && x.v.is_empty());
}

fn main() {
    ok_drop_no_user_impl_assign()
}
