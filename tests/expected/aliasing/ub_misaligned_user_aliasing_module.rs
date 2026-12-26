// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! With aliasing checks: user code whose path looks like that of Kani's aliasing monitor, a module
//! `aliasing` at the crate's root, with a static of its own, and a module `kani::aliasing` in it.
//! Kani leaves the monitor out of its alignment check, but this code must still be checked. The
//! accesses are ones that only Kani's check covers: discriminant reads, slice elements, and
//! `ptr::read` in the standard library. Miri reports each harness without `ok` in its name as
//! undefined behavior.

use std::hint::black_box;
use std::ptr;

/// A pointer `offset` bytes past the start of an 8-aligned buffer.
fn at<T>(buf: &mut [u64; 4], offset: usize) -> *mut T {
    unsafe { (buf.as_mut_ptr() as *mut u8).add(offset).cast() }
}

mod aliasing {
    pub static mut ALIASING_STATE: u8 = 0;

    pub struct Word(pub u32);

    pub unsafe fn is_some(p: *const Option<u32>) -> bool {
        unsafe { ALIASING_STATE = 1 };
        unsafe { matches!(*p, Some(_)) }
    }

    pub mod kani {
        pub mod aliasing {
            pub unsafe fn write_element(s: *mut [u32], i: usize, v: u32) {
                unsafe { (*s)[i] = v }
            }
        }
    }
}

#[kani::proof]
fn aliasing_module_discriminant() {
    let mut buf = [0u64; 4];
    black_box(unsafe { aliasing::is_some(at(&mut buf, 1)) });
}

#[kani::proof]
fn kani_aliasing_module_slice_write() {
    let mut buf = [0u64; 4];
    let s = ptr::slice_from_raw_parts_mut(at::<u32>(&mut buf, 1), 4);
    unsafe { aliasing::kani::aliasing::write_element(s, 2, 9) };
}

/// `ptr::read::<ub_misaligned_user_aliasing_module::aliasing::Word>`: a function of the standard
/// library, instantiated with a type of the module `aliasing`.
#[kani::proof]
fn std_read_of_module_type() {
    let mut buf = [0u64; 4];
    let w = unsafe { ptr::read(at::<aliasing::Word>(&mut buf, 1)) };
    black_box(w.0);
}

#[kani::proof]
fn aligned_ok() {
    let mut buf = [0u64; 4];
    black_box(unsafe { aliasing::is_some(at(&mut buf, 8)) });
    let s = ptr::slice_from_raw_parts_mut(at::<u32>(&mut buf, 4), 4);
    unsafe { aliasing::kani::aliasing::write_element(s, 2, 9) };
    black_box(unsafe { ptr::read(at::<aliasing::Word>(&mut buf, 4)) }.0);
}
