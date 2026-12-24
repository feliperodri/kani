#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# In the ungated mode of footprint contracts, a function written in custom MIR (`#[custom_mir]`)
# that a harness reaches fails the build, with an error that names the function, whatever crate
# it comes from: rustc runs none of its passes on such a body, so it gets none of rustc's UB
# checks. Each function here reads a `u32` through a misaligned pointer, and each comes from a
# macro marked `#[allow_internal_unstable(custom_mir, core_intrinsics)]`, so that no crate enables
# `custom_mir`: a local macro, a dependency's exported macro, a dependency's own macro and a proc
# macro. A crate that enables the feature fails too, also through `-Zcrate-attr`, and so does a
# dependency that enables it.

FLAGS="-Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12"
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_BUILD_RUSTFLAGS

kani macro.rs $FLAGS
echo "custom MIR from a local macro: exit status $?"
RUSTFLAGS="-Zcrate-attr=feature(custom_mir,core_intrinsics)" kani crate_attr.rs $FLAGS
echo "custom MIR with the feature in -Zcrate-attr: exit status $?"

for project in cargo-dep-macro cargo-dep-self cargo-proc-macro cargo-dep-feature; do
  ( cd "$project/app" && rm -rf target )
done
( cd cargo-dep-macro/app && cargo kani $FLAGS )
echo "custom MIR from a dependency's exported macro: exit status $?"
( cd cargo-dep-self/app && cargo kani $FLAGS )
echo "custom MIR in a dependency, from its own macro: exit status $?"
( cd cargo-proc-macro/app && cargo kani $FLAGS )
echo "custom MIR from a proc macro: exit status $?"
( cd cargo-dep-feature/app && cargo kani $FLAGS )
echo "a dependency that enables custom_mir: exit status $?"
for project in cargo-dep-macro cargo-dep-self cargo-proc-macro cargo-dep-feature; do
  ( cd "$project/app" && rm -rf target )
done
