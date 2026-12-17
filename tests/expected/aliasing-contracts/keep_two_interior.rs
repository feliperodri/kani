// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_two --cbmc-args --object-bits 12

//! Two kept pointers below one interior-mutable reborrow `m` the function created: the stub's two
//! keeps are siblings, and a foreign write leaves an interior-mutable Reserved node where the
//! body's local write makes `m` Active, so the stub could miss undefined behavior. The proof fails
//! closed: footprints do not describe such keeps yet.

use std::cell::Cell;
#[kani::footprint(rd(v), rd(v), rd(v), returns(ret.0 = keep_mut(v)), returns(ret.1 = keep_mut(v)))]
#[kani::ensures(|r: &(*mut Cell<u8>, *mut Cell<u8>)| r.0 == v && r.1 == v)]
unsafe fn two(v: *mut Cell<u8>) -> (*mut Cell<u8>, *mut Cell<u8>) {
    let m = unsafe { &mut *v };
    let k1 = unsafe { &mut *(m as *mut Cell<u8>) };
    let k2 = unsafe { &mut *(m as *mut Cell<u8>) };
    (k1 as *mut Cell<u8>, k2 as *mut Cell<u8>)
}

#[kani::proof_for_contract(two)]
fn check_two() {
    let mut c: Cell<u8> = Cell::new(kani::any());
    let _ = unsafe { two(&raw mut c) };
}
