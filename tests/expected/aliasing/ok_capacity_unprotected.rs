// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! With 64 tags alive, new references that are not function arguments, and a function argument
//! that is a shared reference to a `Cell` (no protector applies inside a cell), get the unknown
//! tag without failing: only accesses through them could be affected, and there are none. (A
//! reborrow of a reference created at capacity reads through the unknown tag, and fails as
//! unsupported, so the references here are direct borrows of locals.)
//! The capacity is the tag-table fallback's (`KANI_ALIASING_MONITOR=table`); the watched-tag
//! monitor has no bound on the number of tags and verifies the harness too.
use std::cell::Cell;

#[inline(never)]
fn g(_c: &Cell<u8>, p: *mut u8) {
    unsafe { *p = 3 };
}

#[kani::proof]
fn ok_capacity_unprotected() {
    let mut x = 0u8;
    let p = &mut x as *mut u8;
    let c = Cell::new(0u8);
    let pc = c.as_ptr();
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
    let _b58 = &y;
    let _b59 = &y;
    let _b60 = &y;
    let _b61 = &y;
    let _b62 = &y;
    let _b63 = &y;
    let _b64 = &y;
    let _b65 = &y;
    let _b66 = &y;
    let _b67 = &y;
    let _b68 = &y;
    let _b69 = &y;
    unsafe { *p = 1 };
    g(&c, pc);
}
