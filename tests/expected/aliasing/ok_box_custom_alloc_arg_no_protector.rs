// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A `Box` with a custom allocator is passed to a function that allocates a second `Box` from the
// same memory while the first one is alive. Miri retags and protects only the pointer of a `Box`
// with the global allocator, and treats this one like a raw pointer, so the write of the second
// `Box`'s value does not violate a protector, and Miri accepts the program. (Reduced from `test3`
// of Miri's `tests/pass/box-custom-alloc.rs`.)
use std::alloc::{AllocError, Allocator, Layout};
use std::ptr::{NonNull, slice_from_raw_parts_mut};

static mut ALLOCATION: usize = 0;

#[derive(Clone, Copy)]
struct A;

unsafe impl Allocator for A {
    fn allocate(&self, _layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        NonNull::new(slice_from_raw_parts_mut(&raw mut ALLOCATION as *mut u8, 8)).ok_or(AllocError)
    }
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

fn foo<B: Allocator>(a: B, b1: Box<usize, B>) {
    assert_eq!(*b1, 1);
    let b3 = Box::new_in(3usize, a);
    assert_eq!(*b3, 3);
}

#[kani::proof]
fn ok_box_custom_alloc_arg_no_protector() {
    let b1 = Box::new_in(1usize, A);
    foo(A, b1);
}
