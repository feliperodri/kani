// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_read_only_callee_arg_reassigned_match_write`, with an arm that stores a pointer derived
//! from the argument in a static: the stored pointer has the callee's entry tag, which the
//! caller's later write disables, so the read through it is undefined behavior.

static mut S: *const u8 = std::ptr::null();

#[inline(never)]
fn f(mut flag: bool, x: &mut u8) -> u8 {
    let v = *x;
    match flag {
        true => unsafe { S = &raw const *x },
        false => {}
    }
    flag = false;
    let _ = flag;
    v
}

#[kani::proof]
fn ub_read_only_callee_arg_reassigned_match_store() {
    let mut a = 0u8;
    let r = &mut a;
    let _ = f(true, r);
    *r = 1;
    let _v = unsafe { *S };
}
