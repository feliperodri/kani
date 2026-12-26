#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# `escapes.rs` with no exposure slots (`KANI_ALIASING_EXPOSE_SLOTS=0`): the clause of the pointers
# that the loop carries, checked where an iteration ends, is then the only check that fails (with
# the exposure slots, the run that watches the victim in one of them also fails the check of the
# slots where the iteration ends, which hides a missing clause check).

FLAGS="-Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z loop-contracts -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12"
unset RUSTFLAGS KANI_LOG KANI_REACH_DEBUG CACHE_STATS GLIBC_TUNABLES KANI_ALIASING_MONITOR \
  KANI_ALIASING_LOOP_USABLE KANI_ALIASING_COST_OPTS KANI_ALIASING_ALARM_LABELS

KANI_ALIASING_EXPOSE_SLOTS=0 kani escapes.rs $FLAGS > out.txt 2>&1
echo "exit status $?"
grep -E '^(Failed Checks|VERIFICATION|Complete)' out.txt
echo "failed checks: $(grep -c '^Failed Checks:' out.txt)"
rm -f out.txt
