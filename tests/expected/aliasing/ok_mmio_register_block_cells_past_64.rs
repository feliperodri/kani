// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The shape of a memory-mapped register block as register-access crates declare it: registers
//! that wrap an `UnsafeCell`, at fixed offsets with reserved gaps, many of them past the block's
//! first 64 bytes. A driver keeps the block's address and turns it into a shared reference to the
//! whole block for each access, then reads and writes the registers through it. The checks must
//! locate every register's cell to check the accesses: none is undefined behavior.
use std::alloc::{Layout, alloc_zeroed, dealloc};
use std::cell::UnsafeCell;
use std::ops::Deref;

#[repr(transparent)]
struct Reg {
    value: UnsafeCell<u32>,
}

impl Reg {
    fn read(&self) -> u32 {
        unsafe { self.value.get().read_volatile() }
    }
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
    base: *const T,
}

impl<T> Deref for Mapped<T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.base }
    }
}

#[kani::proof]
fn ok_mmio_register_block_cells_past_64() {
    let layout = Layout::new::<Page>();
    let backing = unsafe { alloc_zeroed(layout) };
    assert!(!backing.is_null());
    let regs: Mapped<Page> = Mapped { base: backing as *const Page };
    regs.ctrl.write(1);
    regs.ack.write(regs.ctrl.read());
    regs.prod.write(5);
    let cons = regs.cons.read();
    regs.cons.write(cons + 1);
    assert!(regs.prod.read() == 5 && regs.cons.read() == 1 && regs.ack.read() == 1);
    unsafe { dealloc(backing, layout) };
}
