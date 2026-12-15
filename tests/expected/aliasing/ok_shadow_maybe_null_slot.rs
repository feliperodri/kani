// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! Stores, loads and copies of pointers through a pointer that may be null, checked before the
//! access. The model reads the tags in shadow memory through that pointer, which is null in some
//! executions.

#[kani::proof]
fn ok_store_through_maybe_null() {
    let mut x = 0u8;
    let mut slot: *mut u8 = core::ptr::null_mut();
    let pp: *mut *mut u8 = if kani::any() { &mut slot } else { core::ptr::null_mut() };
    if !pp.is_null() {
        let r = &mut x;
        unsafe { *pp = r };
        let p = unsafe { *pp };
        unsafe { *p = 2 };
        assert!(x == 2);
    }
}

#[kani::proof]
fn ok_load_through_maybe_null() {
    let x = 1u8;
    let slot: *const u8 = &x;
    let pp: *const *const u8 = if kani::any() { &slot } else { core::ptr::null() };
    if !pp.is_null() {
        let p = unsafe { *pp };
        assert!(unsafe { *p } == 1);
    }
}

/// `None` is the null niche of `Option<&mut &u8>`.
#[kani::proof]
fn ok_option_ref_payload() {
    let x = 1u8;
    let y = 2u8;
    let mut r: &u8 = &y;
    let o: Option<&mut &u8> = if kani::any() { Some(&mut r) } else { None };
    if let Some(slot) = o {
        *slot = &x;
    }
    assert!(*r == 1 || *r == 2);
}

#[inline(never)]
fn pick(b: bool, p: *mut *const u8) -> *mut *const u8 {
    if b { p } else { core::ptr::null_mut() }
}

#[kani::proof]
fn ok_returned_maybe_null() {
    let x = 1u8;
    let mut slot: *const u8 = &x;
    let pp = pick(kani::any(), &mut slot);
    if !pp.is_null() {
        let p = unsafe { *pp };
        assert!(unsafe { *p } == 1);
    }
}

/// A copy of pointers, without their tags, into a destination that may be null.
#[kani::proof]
fn ok_copy_into_maybe_null() {
    let x = 1u8;
    let src: [*const u8; 2] = [&x, &x];
    let mut dst: [*const u8; 2] = [core::ptr::null(); 2];
    let d: *mut *const u8 = if kani::any() { dst.as_mut_ptr() } else { core::ptr::null_mut() };
    if !d.is_null() {
        unsafe { core::ptr::copy_nonoverlapping(src.as_ptr(), d, 2) };
    }
}
