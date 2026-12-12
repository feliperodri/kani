// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The pointer of a `Box` with a custom allocator keeps the tag of the pointer it was built from,
// and here the checks do not know that tag: the allocator gets its memory from a call through a
// function pointer. Miri accepts the program, but the accesses through the `Box` must fail as
// unsupported rather than pass.
use std::alloc::{AllocError, Allocator, Layout};
use std::ptr::{NonNull, slice_from_raw_parts_mut};

static mut MEMORY: u64 = 0;

fn memory() -> *mut u8 {
    &raw mut MEMORY as *mut u8
}

struct ViaFnPtr(fn() -> *mut u8);

unsafe impl Allocator for ViaFnPtr {
    fn allocate(&self, _layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        NonNull::new(slice_from_raw_parts_mut((self.0)(), 8)).ok_or(AllocError)
    }
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

#[kani::proof]
fn unsupported_box_custom_alloc_unknown_tag() {
    let b = Box::new_in(7u64, ViaFnPtr(memory));
    assert_eq!(*b, 7);
}
