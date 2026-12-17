// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A footprint source that is a `Box`. The harness drops the returned `Box`, which the call wrote:
//! the proof ran from a havoc and does not follow the harness's borrow state past the call, so the
//! drop's accesses fail as undecided. A stub would forget the returned pointer's tag too.

#[kani::footprint(wr(b))]
#[kani::modifies(&*b)]
fn set_box(mut b: Box<u8>) -> Box<u8> {
    *b = 3;
    b
}

#[kani::proof_for_contract(set_box)]
fn check_set_box() {
    let b = Box::new(kani::any::<u8>());
    let _ = set_box(b);
}
