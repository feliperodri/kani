// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The call of `ub_dyn_fnonce_arg_tag_slots`, writing through the valid pointer `s` instead: the
//! closure's vtable shim must give `s` its own tag, not the unknown one past the caller's tags.

#[kani::proof]
fn ok_dyn_fnonce_arg_tag_slots() {
    let mut x = 0i32;
    let r1 = &mut x;
    let q = r1 as *mut i32;
    x = 5;
    let s = &raw mut x;
    let c = |_q: *mut i32, s: *mut i32| unsafe { *s = 1 };
    let b: Box<dyn FnOnce(*mut i32, *mut i32)> = Box::new(c);
    b(q, s);
}
