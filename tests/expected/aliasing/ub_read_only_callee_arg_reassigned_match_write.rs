// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function whose parameter is set to a constant only after a `match` on it is not read-only:
//! the `match` sees the caller's value, here `true`, whose arm writes through another pointer to
//! the bytes of the protected `&mut` argument. The function keeps its protector, and the write is
//! undefined behavior.

static mut P: *mut u8 = std::ptr::null_mut();

#[inline(never)]
fn f(mut flag: bool, x: &mut u8) -> u8 {
    let v = *x;
    match flag {
        true => unsafe { *P = 7 },
        false => {}
    }
    flag = false;
    let _ = flag;
    v
}

#[kani::proof]
fn ub_read_only_callee_arg_reassigned_match_write() {
    let mut a = 0u8;
    unsafe { P = &raw mut a };
    let _ = f(true, &mut a);
}
