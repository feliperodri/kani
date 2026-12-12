// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Mutable references to the contents of a `Box` with a custom allocator are retagged like any
// other reference, although the `Box`'s own pointer is not. Writing through `s` disables `r`, so
// the write through `r` is undefined behavior.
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
fn ub_box_custom_alloc_mut_reborrow() {
    let mut b = Box::new_in(0u8, Fwd);
    let r: &mut u8 = unsafe { &mut *(&mut *b as *mut u8) };
    let s: &mut u8 = &mut *b;
    *s = 1;
    *r = 2;
}
