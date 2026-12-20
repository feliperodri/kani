// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The twin of `ok_mmio_register_block_cells_past_64`: a write through a raw pointer to a reserved
//! byte of the block past its first 64 bytes, which a live shared reference to the block holds
//! frozen (it is no register), so reading it through that reference afterwards is undefined
//! behavior.
use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::cell::UnsafeCell;

#[repr(transparent)]
struct Reg {
    value: UnsafeCell<u32>,
}

#[repr(C)]
struct Page {
    id: [Reg; 2],
    _reserved0: [u8; 0x18],
    ctrl: Reg,
    ack: Reg,
    _reserved1: [u8; 0x58],
    prod: Reg,
    cons: Reg,
    _reserved2: [u8; 0x178],
}

#[kani::proof]
fn ub_mmio_register_block_reserved_write() {
    let layout = Layout::new::<Page>();
    let backing = unsafe { alloc_zeroed(layout) };
    assert!(!backing.is_null());
    let page: &Page = unsafe { &*(backing as *const Page) };
    // Byte 0x88 is the first of `_reserved2`.
    unsafe { *backing.add(0x88) = 1 };
    assert!(page._reserved2[0] == 1);
    unsafe { dealloc(backing, layout) };
}
