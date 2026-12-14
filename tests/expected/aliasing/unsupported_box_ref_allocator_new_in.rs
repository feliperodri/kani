// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `Box::new_in` with an allocator that holds a reference. Miri accepts the program.
// `Box::assume_init` transmutes the whole `Box<MaybeUninit<u8>, A>`, which Miri retags at the
// source type too, and the checks cannot match the source's two pointers (the `Box`'s and the
// allocator's reference) with the destination's, so the transmute fails as unsupported rather
// than pass.
use std::alloc::{AllocError, Allocator, Global, Layout};
use std::ptr::NonNull;

struct Counter {
    n: u8,
}

unsafe impl Allocator for Counter {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate(layout)
    }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }
}

#[kani::proof]
fn unsupported_box_ref_allocator_new_in() {
    let c = Counter { n: 0 };
    let b = Box::new_in(5u8, &c);
    assert_eq!(*b, 5);
    assert_eq!(c.n, 0);
}
