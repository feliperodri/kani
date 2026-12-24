#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# The compiler reads its environment through one reader, which records in the metadata every
# variable it read that was set. In the ungated mode of footprint contracts Kani accepts the
# variables that only change what the compiler logs or prints (`KANI_LOG`, `CACHE_STATS`,
# `KANI_REACH_DEBUG`, `GLIBC_TUNABLES`), with any value: any other variable that the compiler read
# keeps the footprint stubs gated (the caller fails, GATED, with a line that names the variable).
# A build that cargo reuses keeps the variables of the run that made it, until `--force-build`.

FLAGS="-Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12"
unset RUSTFLAGS KANI_LOG KANI_REACH_DEBUG CACHE_STATS GLIBC_TUNABLES KANI_ALIASING_MONITOR \
  KANI_ALIASING_EXPOSE_SLOTS KANI_ALIASING_LOOP_USABLE KANI_ALIASING_COST_OPTS \
  KANI_ALIASING_ALARM_LABELS

kani gate.rs $FLAGS
echo "no variable: exit status $?"
KANI_ALIASING_MONITOR=table kani gate.rs $FLAGS
echo "KANI_ALIASING_MONITOR: exit status $?"
KANI_ALIASING_EXPOSE_SLOTS=2 kani gate.rs $FLAGS
echo "KANI_ALIASING_EXPOSE_SLOTS: exit status $?"
KANI_ALIASING_LOOP_USABLE=1 kani gate.rs $FLAGS
echo "KANI_ALIASING_LOOP_USABLE: exit status $?"
KANI_LOG=kani_driver=debug kani gate.rs $FLAGS > /dev/null 2>&1
echo "KANI_LOG: exit status $?"
GLIBC_TUNABLES=glibc.malloc.hugetlb=0 kani gate.rs $FLAGS
echo "GLIBC_TUNABLES: exit status $?"

cd cargo-cached
rm -rf target
KANI_ALIASING_EXPOSE_SLOTS=2 cargo kani $FLAGS
echo "cargo kani with KANI_ALIASING_EXPOSE_SLOTS: exit status $?"
cargo kani $FLAGS
echo "cargo kani without it, reusing the build: exit status $?"
cargo kani --force-build $FLAGS
echo "cargo kani without it, --force-build: exit status $?"
rm -rf target
