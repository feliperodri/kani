// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ok_mmio_register_block_cells_past_64` with the block's address kept as an integer, as drivers
//! of memory-mapped registers do: the shared reference to the block is created from a pointer made
//! from that integer. The checks locate the registers' cells, but cannot follow an `UnsafeCell`
//! reached through a pointer created from an integer, so the write to a register past the first 64
//! bytes fails as unsupported (no undefined behavior under Miri). One access keeps the model small
//! for both monitors.
use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::cell::UnsafeCell;
use std::ops::Deref;

#[repr(transparent)]
struct Reg {
    value: UnsafeCell<u32>,
}

impl Reg {
    fn write(&self, v: u32) {
        unsafe { self.value.get().write_volatile(v) }
    }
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

/// A block of registers known by its address.
struct Mapped<T> {
    base: u64,
    _type: std::marker::PhantomData<fn() -> T>,
}

impl<T> Deref for Mapped<T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*(self.base as *const T) }
    }
}

#[kani::proof]
fn unsupported_mmio_register_block_from_integer() {
    let layout = Layout::new::<Page>();
    let backing = unsafe { alloc_zeroed(layout) };
    assert!(!backing.is_null());
    let regs: Mapped<Page> = Mapped { base: backing as u64, _type: std::marker::PhantomData };
    regs.cons.write(1);
    unsafe { dealloc(backing, layout) };
}
