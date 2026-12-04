// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Writing through a pointer whose tag a foreign write disabled, inside a closure called through
//! `Box<dyn FnOnce>`. The call goes through `<dyn FnOnce as FnOnce>::call_once(*self, args)`,
//! which runs the closure's vtable shim: its first argument is a raw pointer to the closure,
//! which the caller passes by value. If the caller lists no tag for it, the shim gives `q` the
//! tag of `s`, which is valid, and the write passes.

#[kani::proof]
fn ub_dyn_fnonce_arg_tag_slots() {
    let mut x = 0i32;
    let r1 = &mut x;
    let q = r1 as *mut i32;
    x = 5; // a foreign write: the tag `q` carries is disabled
    let s = &raw mut x;
    let c = |q: *mut i32, _s: *mut i32| unsafe { *q = 1 };
    let b: Box<dyn FnOnce(*mut i32, *mut i32)> = Box::new(c);
    b(q, s);
}
