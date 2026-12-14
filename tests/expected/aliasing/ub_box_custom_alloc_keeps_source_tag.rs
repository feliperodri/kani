// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The pointer of a `Box` with a custom allocator keeps the tag of the pointer it was built from:
// here the tag of `r`. A write through the root of `x` disables `r`, so reading through the `Box`
// afterwards is undefined behavior.
use std::alloc::{AllocError, Allocator, Layout};
use std::ptr::NonNull;

struct NoAlloc;

unsafe impl Allocator for NoAlloc {
    fn allocate(&self, _layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Err(AllocError)
    }
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

#[kani::proof]
fn ub_box_custom_alloc_keeps_source_tag() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r: &mut u8 = unsafe { &mut *p };
    let b = unsafe { Box::from_raw_in(r as *mut u8, NoAlloc) };
    unsafe { *p = 1 };
    assert_eq!(*b, 1);
}
