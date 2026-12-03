// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `through` gets a raw pointer whose tag is the last one its caller created, and passes a fresh
//! reference to it to a call: once the call returns, the reference is dropped unless the callee
//! kept it, which brings the number of tags back to exactly `through`'s frame on one path. On the
//! other, `keep` stores the reference, which must then survive both returns.

#[inline(never)]
fn keep(c: bool, x: &mut u8, slot: &mut Option<*mut u8>) {
    if c {
        *slot = Some(x as *mut u8);
    }
}

#[inline(never)]
fn through(c: bool, p: *mut u8, slot: &mut Option<*mut u8>) {
    keep(c, unsafe { &mut *p }, slot);
}

#[kani::proof]
fn ok_ret_drop_tag_at_frame() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let mut slot = None;
    let c: bool = kani::any();
    let p = unsafe { &mut *base } as *mut u8;
    through(c, p, &mut slot);
    if let Some(s) = slot {
        let _v = unsafe { *s };
    }
    unsafe { *base = 1 };
}
