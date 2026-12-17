// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_consume_in --cbmc-args --object-bits 12

//! The stub of `frees(b)` drops the `Box`, which for another allocator runs the allocator's code
//! after the value havoc: `frees` needs the global allocator.

#![feature(allocator_api)]
use std::alloc::{AllocError, Allocator, Global, Layout};
use std::ptr::NonNull;

struct Forwarding;

unsafe impl Allocator for Forwarding {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Global.allocate(layout)
    }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        unsafe { Global.deallocate(ptr, layout) }
    }
}

#[kani::footprint(frees(b))]
fn consume_in(b: Box<u8, Forwarding>) {
    drop(b)
}

#[kani::proof_for_contract(consume_in)]
fn check_consume_in() {
    consume_in(Box::new_in(kani::any(), Forwarding));
}
