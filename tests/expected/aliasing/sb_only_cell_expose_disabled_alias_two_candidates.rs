// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control (Miri accepts): two exposed candidates for a write through a pointer created from an
//! integer: `d`, a mutable reborrow of a shared reference `f`, and a `Cell` made from `s`, which
//! is Disabled. For `f` (Frozen) Miri cannot tell whether the write is local (through `d`) or
//! foreign (through the `Cell`), so it leaves `f` as it is: no UB. A checker that drops the
//! `Cell` as a candidate because `s` is Disabled sees the write as local to `f`: a false alarm.

use std::cell::Cell;

#[inline(never)]
fn to_mut(p: *const u32) -> *mut u32 {
    p as *mut u32
}

#[kani::proof]
fn sb_only_cell_expose_disabled_alias_two_candidates() {
    let mut x: u32 = 1;
    let base = &raw mut x;
    let s: &mut u32 = unsafe { &mut *base };
    let c: &Cell<u32> = unsafe { &*(s as *mut u32 as *const Cell<u32>) };
    let _ = c as *const Cell<u32> as usize;
    unsafe { *base = 2 };
    let f: &u32 = unsafe { &*base };
    let d: &mut u32 = unsafe { &mut *to_mut(f) };
    let p = d as *mut u32 as usize as *mut u32;
    unsafe { *p = 5 };
}
