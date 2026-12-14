// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Tree Borrows protects a `&mut Cell<u8>` argument inside its cells too (a protected `&mut` to an
//! `UnsafeCell` is Reserved without interior mutability), so the write through the pointer it
//! comes from is undefined behavior even though the argument is never used. With 58 borrows of `y`
//! alive when the function starts, the checks track the protector and report the write. (Only
//! shared references are exempt inside cells; see `ok_capacity_unprotected`.)
//!
//! With the tag-table fallback (`KANI_ALIASING_MONITOR=table`), which has 64 tags, the
//! function-entry retag gets the unknown tag, and the retag must fail as unsupported rather than
//! lose the protector. The count is exact for it: with 58 borrows of `y`, the caller's reborrow
//! of `r` for the call takes the 64th tag and the callee's protected retag is the first one past
//! capacity. With 57 borrows the table tracks the protector and reports the write; with 59, the
//! reborrow at the call gets the unknown tag and the entry retag's read fails as unsupported
//! first.
use std::cell::Cell;

#[inline(never)]
fn f(_r: &mut Cell<u8>, p: *mut Cell<u8>) {
    unsafe { *p = Cell::new(2) };
}

#[kani::proof]
fn ub_unmodeled_protector_capacity_mut_cell() {
    let mut x = Cell::new(0u8);
    let p = &mut x as *mut Cell<u8>;
    let r: &mut Cell<u8> = unsafe { &mut *p };
    let y = 0u8;
    let _b0 = &y;
    let _b1 = &y;
    let _b2 = &y;
    let _b3 = &y;
    let _b4 = &y;
    let _b5 = &y;
    let _b6 = &y;
    let _b7 = &y;
    let _b8 = &y;
    let _b9 = &y;
    let _b10 = &y;
    let _b11 = &y;
    let _b12 = &y;
    let _b13 = &y;
    let _b14 = &y;
    let _b15 = &y;
    let _b16 = &y;
    let _b17 = &y;
    let _b18 = &y;
    let _b19 = &y;
    let _b20 = &y;
    let _b21 = &y;
    let _b22 = &y;
    let _b23 = &y;
    let _b24 = &y;
    let _b25 = &y;
    let _b26 = &y;
    let _b27 = &y;
    let _b28 = &y;
    let _b29 = &y;
    let _b30 = &y;
    let _b31 = &y;
    let _b32 = &y;
    let _b33 = &y;
    let _b34 = &y;
    let _b35 = &y;
    let _b36 = &y;
    let _b37 = &y;
    let _b38 = &y;
    let _b39 = &y;
    let _b40 = &y;
    let _b41 = &y;
    let _b42 = &y;
    let _b43 = &y;
    let _b44 = &y;
    let _b45 = &y;
    let _b46 = &y;
    let _b47 = &y;
    let _b48 = &y;
    let _b49 = &y;
    let _b50 = &y;
    let _b51 = &y;
    let _b52 = &y;
    let _b53 = &y;
    let _b54 = &y;
    let _b55 = &y;
    let _b56 = &y;
    let _b57 = &y;
    f(r, p);
}
