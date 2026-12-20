// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ub_write_immutable_copied_from_static_initial`: the copied pointers point to `static
//! mut`s, whose memory is writable. Miri (Tree Borrows): no UB.
#[derive(Clone, Copy)]
struct Q(*mut i32);
unsafe impl Sync for Q {}

static mut BUF: i32 = 0;
static mut BUF2: [i32; 2] = [0; 2];
static mut TABLE: [Q; 2] = [Q(&raw mut BUF), Q(&raw mut BUF2 as *mut i32)];

#[kani::proof]
fn ok_static_mut_target_copied_from_static_initial_write() {
    let mut local = [Q(std::ptr::null_mut()); 2];
    unsafe { std::ptr::copy_nonoverlapping(&raw const TABLE as *const Q, local.as_mut_ptr(), 2) };
    unsafe { *local[1].0 = 2 };
    assert!(unsafe { (*(&raw const BUF2))[0] } == 2);
}
