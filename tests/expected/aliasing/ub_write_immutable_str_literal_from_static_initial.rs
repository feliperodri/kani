// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A static's initial data holds a pointer to a string literal's bytes, which are read-only: a
//! write through it is undefined behavior. Miri (Tree Borrows): UB, "writing to allocN which is
//! read-only".
#[derive(Clone, Copy)]
struct P8(*const u8);
unsafe impl Sync for P8 {}

static SL: P8 = P8("abc".as_ptr());

#[kani::proof]
fn ub_write_immutable_str_literal_from_static_initial() {
    unsafe { *(SL.0 as *mut u8) = b'x' };
}
