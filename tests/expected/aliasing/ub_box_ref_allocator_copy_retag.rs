// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Copying a `Box<u8, &Counter>` retags the reference in its allocator (Miri visits the allocator
// like the field of a struct). The write through `p` disables that reference, so the copy's
// retag of it, a read through a disabled tag, is undefined behavior. (The `Box` is built with
// `from_raw_in`: see `unsupported_box_ref_allocator_new_in`.)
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
fn ub_box_ref_allocator_copy_retag() {
    let mut c = Counter { n: 0 };
    let p = &raw mut c;
    let raw = Global.allocate(Layout::new::<u8>()).unwrap().as_ptr() as *mut u8;
    unsafe { raw.write(5) };
    let b = unsafe { Box::from_raw_in(raw, &*p) };
    unsafe { (*p).n = 1 };
    let b2 = b;
    std::mem::forget(b2);
}
