// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A user trait method that takes `self` by value, called through `dyn` (`unsized_fn_params`):
//! the vtable entry is the method's shim, whose receiver is a raw pointer. The method writes
//! through its first pointer argument, whose tag a foreign write disabled. Miri reports UB (Tree
//! and Stacked Borrows).
#![allow(internal_features)]
#![feature(unsized_fn_params)]

trait Consume {
    fn consume(self, q: *mut i32, s: *mut i32);
}

struct A;

impl Consume for A {
    fn consume(self, q: *mut i32, _s: *mut i32) {
        unsafe { *q = 1 }
    }
}

#[kani::proof]
fn ub_dyn_by_value_self_arg_tag_slots() {
    let mut x = 0i32;
    let q = &mut x as *mut i32;
    x = 5; // a foreign write: the tag `q` carries is disabled
    let s = &raw mut x;
    let b: Box<dyn Consume> = Box::new(A);
    (*b).consume(q, s);
}
