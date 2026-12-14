// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `ub_box_global_arg_foreign_write` with a custom allocator that forwards to the global one. Miri
// does not retag or protect the pointer of a `Box` with a custom allocator: the `Box` keeps the
// tag of the allocation, `p` derives from it, and Miri accepts the program.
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

#[inline(never)]
fn foo(p: *mut usize, b1: Box<usize, Fwd>) {
    assert_eq!(*b1, 1);
    unsafe { *p = 3 };
    assert_eq!(*b1, 3);
}

#[kani::proof]
fn ok_box_custom_alloc_arg_foreign_write() {
    let mut b1 = Box::new_in(1usize, Fwd);
    let p: *mut usize = &mut *b1;
    foo(p, b1);
}
