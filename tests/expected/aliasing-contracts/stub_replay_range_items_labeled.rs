// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z aliasing-footprints-ungated -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The replay label of a footprint item names the item as written, range included, and the stub's
//! function by its path: two functions named `access` in two modules, with footprints
//! `wr(p[0..2])` and `rd(p.bytes[0..1])`, each replayed through a pointer whose borrow a write
//! disabled. Miri reports the same undefined behavior in both: the bodies make these accesses.

mod m1 {
    #[kani::footprint(wr(p[0..2]))]
    #[kani::modifies(p, p.wrapping_add(1))]
    pub unsafe fn access(p: *mut u8) {
        unsafe {
            *p = 1;
            *p.add(1) = 2;
        }
    }

    #[kani::proof_for_contract(access)]
    #[kani::pointer_harness(2)]
    fn check_access() {
        let mut a: [u8; 2] = kani::any();
        unsafe { access(a.as_mut_ptr()) };
    }
}

mod m2 {
    #[kani::footprint(rd(p.bytes[0..1]))]
    pub unsafe fn access(p: *const u16) -> u8 {
        unsafe { *(p as *const u8) }
    }

    #[kani::proof_for_contract(access)]
    #[kani::pointer_harness(2)]
    fn check_access() {
        let a: u16 = kani::any();
        let _ = unsafe { access(&raw const a) };
    }
}

#[kani::proof]
#[kani::stub_verified(m1::access)]
fn range_item() {
    let mut a = [0u8; 2];
    let p = a.as_mut_ptr();
    let q = unsafe { &mut *(p as *mut [u8; 2]) } as *mut [u8; 2] as *mut u8;
    unsafe { *p = 9 };
    unsafe { m1::access(q) };
}

#[kani::proof]
#[kani::stub_verified(m2::access)]
fn bytes_item() {
    let mut a = 0u16;
    let p = &raw mut a;
    let q = unsafe { &mut *p } as *mut u16;
    unsafe { *p = 9 };
    let _ = unsafe { m2::access(q) };
}
