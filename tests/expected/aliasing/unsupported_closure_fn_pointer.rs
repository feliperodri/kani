// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A closure coerced to a function pointer is called through a shim, which cannot name the
//! address the caller calls: the shim does not receive the tags of the arguments, so an access
//! through the reference the closure returns fails as unsupported instead of verifying.

#[kani::proof]
fn ok_closure_fn_pointer() {
    let mut v = 5u8;
    let f: fn(&mut u8) -> &mut u8 = |x| x;
    let r = f(&mut v);
    *r = 6;
    assert!(v == 6);
}
