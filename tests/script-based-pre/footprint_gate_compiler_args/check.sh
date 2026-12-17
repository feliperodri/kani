#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# No mode lifts the gate of footprint stubs in this version, whatever the compiler's arguments
# say: the unstable feature that would lift it, given to the compiler through `RUSTFLAGS`,
# leaves the stub's caller GATED.
RUSTFLAGS="-Cllvm-args=--unstable=aliasing-footprints-ungated" kani gate.rs -Z aliasing-checks \
  -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options \
  --cbmc-args --object-bits 12
