// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The proof is a `should_panic` harness, which Kani reports as verified when its only failures are
//! panics: Kani ends an execution at a panic, so the guard's write while unwinding, and the end
//! check, are never checked. The ungated mode does not count such a proof.

struct WriteBack(*mut u8);

impl Drop for WriteBack {
    fn drop(&mut self) {
        unsafe { *self.0 = 7 };
    }
}

#[kani::footprint(rd(p))]
#[kani::modifies(p)]
unsafe fn read_or_panic(p: *mut u8, fail: bool) {
    let guard = WriteBack(p);
    let _v = unsafe { *p };
    if fail {
        panic!("failed");
    }
    core::mem::forget(guard);
}

#[kani::proof_for_contract(read_or_panic)]
#[kani::should_panic]
fn check_read_or_panic() {
    let mut a: u8 = kani::any();
    unsafe { read_or_panic(&raw mut a, kani::any()) };
}

struct ReadBack(*const u8);

impl Drop for ReadBack {
    fn drop(&mut self) {
        let _v = unsafe { core::ptr::read(self.0) };
    }
}

#[kani::proof]
#[kani::stub_verified(read_or_panic)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let _guard = ReadBack(s as *const u8);
    unsafe { read_or_panic(px, true) };
}
