// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12 --no-unwinding-assertions

//! `ungated_separate_verified` (which lifts with `--object-bits`) with CBMC's
//! `--no-unwinding-assertions`, which cuts the executions past an unwind bound silently: the
//! ungated mode counts no footprint proof from such a run, and the GATED line names the argument.

#[kani::footprint(wr(r), rd(p))]
#[kani::modifies(r)]
unsafe fn write_then_read(r: &mut u8, p: *const u8) -> u8 {
    *r = 1;
    unsafe { *p }
}

// The proof's pointers are generated: the harness's own (separate allocations) and every
// placement within two bytes.
#[kani::proof_for_contract(write_then_read)]
#[kani::pointer_harness(2)]
fn check_write_then_read() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { write_then_read(&mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(write_then_read)]
fn separate_call() {
    let mut x = 0u8;
    let y = 5u8;
    let _v = unsafe { write_then_read(&mut x, &y as *const u8) };
    let _w = x;
}
