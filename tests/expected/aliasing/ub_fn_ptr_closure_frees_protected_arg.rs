// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A closure coerced to a function pointer frees the memory of its reference argument, which the
//! call through the pointer protects: undefined behavior. The checks name the closure's function
//! for calls through function pointers, so it gets the argument's tag.
fn call(x: &mut i32, f: fn(&mut i32)) {
    f(x)
}

#[kani::proof]
fn ub_fn_ptr_closure_frees_protected_arg() {
    call(Box::leak(Box::new(0)), |x| {
        let raw = x as *mut i32;
        drop(unsafe { Box::from_raw(raw) });
    });
}
