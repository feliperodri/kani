// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! As `ub_call_arg_reborrow_fnmut_fn_closure_after_raw`, with idiomatic code: `go(f: &mut F)` calls `f()`, which goes through core's
//! `<&mut F as FnMut>::call_mut`, whose `(**self).call_mut(args)` reborrows `&mut **self` for the
//! closure body (`&self`). The body writes its cell, reads it through a raw pointer with `f`'s tag
//! (foreign to the reborrow, which becomes Frozen), and writes again: Miri UB at the second `set`.
//! The reborrow's type is not the body's parameter's, so it keeps its own tag. Miri also retags
//! the argument at the caller's type, `&mut F`, with a protector, below the reborrow: the read
//! freezes that tag too, and the second `set` is a child write to it as well, which the tag-table
//! monitor reports first.
use std::cell::Cell;

static mut ALIAS: *const u8 = std::ptr::null();

#[inline(never)]
fn go<F: FnMut()>(f: &mut F) {
    unsafe { ALIAS = f as *mut F as *const u8 };
    f();
}

#[kani::proof]
fn ub_call_arg_reborrow_fnmut_ref_param_core_impl() {
    let cell = Cell::new(0u8);
    let mut c = move || {
        cell.set(1);
        let _v = unsafe { std::ptr::read(ALIAS) };
        cell.set(2);
    };
    go(&mut c);
}
