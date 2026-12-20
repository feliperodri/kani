// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A mutable reference created from a pointer in a static's initial data to a promoted constant:
//! the borrow rules let it write (a child of the root), but the memory is read-only, so the write
//! is undefined behavior. Miri (Tree Borrows): UB, "writing to allocN which is read-only".
#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static SP: P = P(&7);

#[kani::proof]
fn ub_write_immutable_mut_ref_from_static_initial() {
    let r = unsafe { &mut *(SP.0 as *mut i32) };
    *r = 1;
}
