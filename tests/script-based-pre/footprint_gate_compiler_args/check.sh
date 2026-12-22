#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# The ungated mode of footprint stubs runs only for kani-driver's
# `-Z aliasing-footprints-ungated`, which also runs the proof record that the mode relies on.
# Given to the compiler alone, through `RUSTFLAGS`, the unstable feature makes the run fail.
FLAGS="-Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options"
RUSTFLAGS="-Cllvm-args=--unstable=aliasing-footprints-ungated" kani gate.rs $FLAGS \
  --cbmc-args --object-bits 12
echo "compiler only: exit status $?"
# With the option, the caller verifies: the proof of its stub verified in the same run.
kani gate.rs $FLAGS -Z aliasing-footprints-ungated --cbmc-args --object-bits 12
echo "with the option: exit status $?"
