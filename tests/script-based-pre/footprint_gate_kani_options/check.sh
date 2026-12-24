#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# In the ungated mode of footprint contracts the compiler records every Kani compiler option it
# ran with, whatever passed it, and Kani compares them with the options it passed itself: a Kani
# compiler option from `RUSTFLAGS` or from cargo's configuration keeps the footprint stubs gated
# (the caller fails, GATED), while a plain rustc option such as `--cfg` does not (the caller
# verifies). `CARGO_ENCODED_RUSTFLAGS` and the `rustflags` of `[build]` also reach cargo's probe of
# the target, which the toolchain's own rustc runs and which rejects a Kani compiler option: such a
# run fails before it compiles anything.

FLAGS="-Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12"
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_BUILD_RUSTFLAGS

RUSTFLAGS="-Cllvm-args=--ignore-global-asm" kani gate.rs $FLAGS
echo "RUSTFLAGS with a Kani compiler option: exit status $?"
RUSTFLAGS="--cfg footprint_gate_cfg" kani gate.rs $FLAGS
echo "RUSTFLAGS with --cfg: exit status $?"

cd cargo-plain
rm -rf target
CARGO_ENCODED_RUSTFLAGS="-Cllvm-args=--no-assert-contracts" cargo kani $FLAGS
echo "CARGO_ENCODED_RUSTFLAGS with a Kani compiler option: exit status $?"
RUSTFLAGS="--cfg footprint_gate_cfg" cargo kani $FLAGS
echo "cargo kani, RUSTFLAGS with --cfg: exit status $?"
rm -rf target

cd ../cargo-config
rm -rf target
cargo kani $FLAGS
echo "the rustflags of [build] with a Kani compiler option: exit status $?"
rm -rf target

cd ../cargo-profile
rm -rf target
cargo kani $FLAGS
echo "the rustflags of a profile with a Kani compiler option: exit status $?"
rm -rf target
