// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A shared reference to the contents of a `Box` with a custom allocator. Writing through the
// `Box`, whose pointer is the reference's parent, disables the reference, so the read through it
// is undefined behavior.
use std::alloc::{AllocError, Allocator, Global, Layout};
use std::ptr::NonNull;

struct Fwd;

unsafe impl Allocator for Fwd {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate(layout)
    }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }
}

#[kani::proof]
fn ub_box_custom_alloc_shared_reborrow() {
    let mut b = Box::new_in(0u8, Fwd);
    let r: &u8 = unsafe { &*(&*b as *const u8) };
    *b = 1;
    assert_eq!(*r, 1);
}
