// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_read_only_callee_arg_reassigned_match_write`, with an arm that frees the allocation the
//! protected argument points into: undefined behavior.

static mut P: *mut u8 = std::ptr::null_mut();

#[inline(never)]
fn f(mut flag: bool, x: &u8) -> u8 {
    let v = *x;
    match flag {
        true => unsafe { drop(Box::from_raw(P)) },
        false => {}
    }
    flag = false;
    let _ = flag;
    v
}

#[kani::proof]
fn ub_read_only_callee_arg_reassigned_match_dealloc() {
    let b = Box::new(5u8);
    let raw = Box::into_raw(b);
    unsafe { P = raw };
    let _ = f(true, unsafe { &*raw });
}
