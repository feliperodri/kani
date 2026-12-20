// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The pointers of a static's initial data copied into a local keep their tags: one of them points
//! to an immutable static, whose memory is read-only, so a write through it is undefined behavior.
//! Miri (Tree Borrows): UB, "writing to allocN which is read-only".
#[derive(Clone, Copy)]
struct P(*const i32);
unsafe impl Sync for P {}

static IMM: i32 = 5;
static SPA: [P; 2] = [P(&7), P(&raw const IMM)];

#[kani::proof]
fn ub_write_immutable_copied_from_static_initial() {
    let mut local = [P(std::ptr::null()); 2];
    unsafe { std::ptr::copy_nonoverlapping(&raw const SPA as *const P, local.as_mut_ptr(), 2) };
    unsafe { *(local[1].0 as *mut i32) = 1 };
}
