// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A `Box` with a custom allocator passed to functions and returned from them, while `p`, derived
// from it before the calls, writes its contents inside one of them. Miri neither retags nor
// protects the `Box`'s pointer at these calls and accepts the program; with the global allocator
// the write in `bump` would violate the protector of `b`.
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
fn pass(b: Box<u32, Fwd>) -> Box<u32, Fwd> {
    b
}

#[inline(never)]
fn bump(p: *mut u32, b: Box<u32, Fwd>) -> Box<u32, Fwd> {
    unsafe { *p += 1 };
    assert_eq!(*b, 2);
    b
}

#[kani::proof]
fn ok_box_custom_alloc_pass_and_return() {
    let mut b = Box::new_in(1u32, Fwd);
    let p: *mut u32 = &mut *b;
    let b = pass(b);
    let b = bump(p, b);
    assert_eq!(*b, 2);
    drop(b);
}
