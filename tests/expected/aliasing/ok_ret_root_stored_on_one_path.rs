// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `stash` stores the root pointer of a local in memory on one path, and a pointer with a tag it
//! created on the other. The root tag is not recorded as stored (no function ever drops it); the
//! fresh one is, and must survive the return.

#[inline(never)]
fn stash(c: bool, root: *mut u8, x: &mut u8, slot: &mut *mut u8) {
    if c {
        *slot = root;
    } else {
        *slot = &mut *x as *mut u8;
    }
}

#[kani::proof]
fn ok_ret_root_stored_on_one_path() {
    let mut a = 0u8;
    let root = &raw mut a;
    let mut slot: *mut u8 = std::ptr::null_mut();
    let c: bool = kani::any();
    stash(c, root, unsafe { &mut *root }, &mut slot);
    let _v = unsafe { *slot };
    unsafe { *root = 1 };
    let _w = unsafe { *root };
}
