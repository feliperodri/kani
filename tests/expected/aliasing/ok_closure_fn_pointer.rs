// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A closure coerced to a function pointer is called through its `FnOnce` shim, which names itself
//! by the address of the coercion: it receives the tag of the argument and returns it, so the
//! access through the reference the closure returns verifies.

#[kani::proof]
fn ok_closure_fn_pointer() {
    let mut v = 5u8;
    let f: fn(&mut u8) -> &mut u8 = |x| x;
    let r = f(&mut v);
    *r = 6;
    assert!(v == 6);
}
