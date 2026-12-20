// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A closure coerced to a function pointer writes through its reference argument: no undefined
//! behavior, and the checks know the argument's tag in the closure's function.
fn call(x: &mut i32, f: fn(&mut i32)) {
    f(x)
}

#[kani::proof]
fn ok_fn_ptr_closure_writes_arg() {
    let mut v = 0;
    call(&mut v, |x| *x += 1);
    assert!(v == 1);
}
