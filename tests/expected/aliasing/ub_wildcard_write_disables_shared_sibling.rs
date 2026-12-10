// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Two sibling pointers are exposed, one only able to read. A write through a pointer created from
//! an integer can only come from the writable one, so it disables the read-only sibling, and
//! using that sibling is UB (Miri: tree_borrows/wildcard/multi_exposed_siblings_unique_writer).
//! Which exposed pointer the write goes through depends on the order in which Tree Borrows
//! visits them: the checks report that they cannot check the access.
#![allow(unused)]

#[kani::proof]
fn ub_wildcard_write_disables_shared_sibling() {
    let mut x = 42u32;
    let base = &mut x as *mut u32;
    let writer = unsafe { &mut *base };
    let reader = unsafe { &*base };
    let int = writer as *mut u32 as usize;
    let _int2 = reader as *const u32 as usize;
    let wild = int as *mut u32;
    unsafe { wild.write(13) };
    let _read = *reader;
}
