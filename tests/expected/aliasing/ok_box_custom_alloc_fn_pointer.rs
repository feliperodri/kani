// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The pointer of a `Box` with a custom allocator keeps the tag of the pointer it was built from
// (Miri retags only `Box`es with the global allocator): here the allocator gets its memory from a
// closure called through a function pointer, whose shim names itself by the coercion's address and
// returns the tag of the static's address. The accesses through the `Box` verify, as Miri accepts
// them.
use std::alloc::{AllocError, Allocator, Layout};
use std::ptr::{NonNull, slice_from_raw_parts_mut};

static mut MEMORY: u64 = 0;

struct ViaFnPtr(fn() -> *mut u8);

unsafe impl Allocator for ViaFnPtr {
    fn allocate(&self, _layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        NonNull::new(slice_from_raw_parts_mut((self.0)(), 8)).ok_or(AllocError)
    }
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

#[kani::proof]
fn ok_box_custom_alloc_fn_pointer() {
    let b = Box::new_in(7u64, ViaFnPtr(|| &raw mut MEMORY as *mut u8));
    assert_eq!(*b, 7);
}
