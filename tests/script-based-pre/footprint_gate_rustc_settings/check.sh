#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# Every crate that Kani compiles, dependencies included, fails with an error that names the setting
# on the rustc settings that Kani rejects: in the ungated mode of footprint contracts, rustc's UB
# checks turned off (`-C debug-assertions=off`, `-Z ub-checks=no`, `-O`, or a cargo profile's
# `debug-assertions = false`), which drops the check of a raw pointer's alignment that finds the
# misaligned read of `misaligned.rs`, and MIR written with `#![feature(custom_mir)]`, on which rustc
# runs no pass (`custom_mir.rs`); in the ungated mode and in any run with aliasing checks,
# `-Z mir-opt-bisect-limit`, which skips rustc's UB checks (also the check of an enum's
# discriminant of `enum_tag.rs`), and the MIR passes that Kani does not choose
# (`-Z mir-enable-passes`, `-Z inline-mir=yes`), such as the one that removes the reborrow whose
# undefined behavior `reborrow.rs` has. Without such a setting the control's caller verifies;
# `--prove-safety-only` turns debug assertions off on purpose and keeps the stubs gated; outside the
# ungated mode, rustc's UB checks may be off, as before.

FLAGS="-Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12"
GATED_MODE="-Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12"
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_BUILD_RUSTFLAGS CARGO_PROFILE_DEV_DEBUG_ASSERTIONS

kani control.rs $FLAGS
echo "control: exit status $?"
for flags in "-Cdebug-assertions=off" "-Zub-checks=no" "-O" "-Zmir-enable-passes=-CheckAlignment" \
    "-Zmir-opt-bisect-limit=0" "-Z mir-opt-bisect-limit=0"; do
  RUSTFLAGS="$flags" kani misaligned.rs $FLAGS
  echo "misaligned read with RUSTFLAGS=$flags: exit status $?"
done
kani enum_tag.rs $FLAGS
echo "invalid enum tag: exit status $?"
RUSTFLAGS="-Zmir-opt-bisect-limit=0" kani enum_tag.rs $FLAGS
echo "invalid enum tag with the bisect limit: exit status $?"
kani custom_mir.rs $FLAGS
echo "misaligned read in custom MIR: exit status $?"
RUSTFLAGS="-Zmir-enable-passes=+ReferencePropagation" kani reborrow.rs $FLAGS
echo "reborrow with a MIR pass: exit status $?"
RUSTFLAGS="-Zmir-enable-passes=+ReferencePropagation" kani reborrow.rs -Z aliasing-checks
echo "reborrow with a MIR pass, aliasing checks only: exit status $?"
# With stubbing, kani-driver passes `-Z inline-mir=no` after `RUSTFLAGS`, so check MIR inlining
# without it.
RUSTFLAGS="-Zinline-mir=yes" kani reborrow.rs -Z aliasing-checks
echo "reborrow with MIR inlining, aliasing checks only: exit status $?"
RUSTFLAGS="-Zmir-opt-bisect-limit=0" kani reborrow.rs -Z aliasing-checks
echo "reborrow with the bisect limit, aliasing checks only: exit status $?"
kani control.rs --prove-safety-only $FLAGS
echo "control with --prove-safety-only: exit status $?"
RUSTFLAGS="-Cdebug-assertions=off" kani misaligned.rs $GATED_MODE
echo "misaligned read with RUSTFLAGS=-Cdebug-assertions=off, gated mode: exit status $?"

for project in cargo-profile cargo-plain cargo-passes cargo-dep/app cargo-dep-bisect/app; do
  ( cd "$project" && rm -rf target )
done
( cd cargo-profile && cargo kani $FLAGS )
echo "cargo profile with debug-assertions = false: exit status $?"
( cd cargo-plain && CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=false cargo kani $FLAGS )
echo "CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=false: exit status $?"
( cd cargo-plain && cargo kani $FLAGS )
echo "cargo, no setting: exit status $?"
( cd cargo-dep/app && cargo kani $FLAGS )
echo "dependency profile with debug-assertions = false: exit status $?"
( cd cargo-passes && cargo kani $FLAGS )
echo "profile rustflags with a MIR pass: exit status $?"
( cd cargo-dep-bisect/app && cargo kani $FLAGS )
echo "dependency profile rustflags with the bisect limit: exit status $?"
for project in cargo-profile cargo-plain cargo-passes cargo-dep/app cargo-dep-bisect/app; do
  ( cd "$project" && rm -rf target )
done
