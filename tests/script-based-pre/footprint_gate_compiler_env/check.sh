#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# The compiler reads its environment through one reader, which records in the metadata every
# variable it read that was set. In the ungated mode of footprint contracts Kani accepts only the
# variables it sets itself for the processes it starts, with the values it gives them
# (`GLIBC_TUNABLES`): any other variable that the compiler read keeps the footprint stubs gated
# (the caller fails, GATED, with a line that names the variable).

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
# Kani sets `GLIBC_TUNABLES` to this value when it is not set: the same value lifts, another
# does not.
GLIBC_TUNABLES=glibc.malloc.hugetlb=1 kani gate.rs $FLAGS
echo "GLIBC_TUNABLES as Kani sets it: exit status $?"
GLIBC_TUNABLES=glibc.malloc.hugetlb=0 kani gate.rs $FLAGS
echo "GLIBC_TUNABLES with another value: exit status $?"
