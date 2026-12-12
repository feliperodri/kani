// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// `Box::new_in` with an allocator that holds a reference. Miri accepts the program. The checks
// lose the tags of the `Box`: `Box::assume_init` transmutes the whole `Box<MaybeUninit<u8>, A>`,
// and a transmute keeps the tag only of a value holding a single pointer, while this `Box` holds
// two (its pointer and the allocator's reference). The accesses through the `Box` must fail as
// unsupported rather than pass.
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
