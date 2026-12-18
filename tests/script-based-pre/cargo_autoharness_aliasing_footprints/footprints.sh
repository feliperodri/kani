#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# An automatic harness cannot prove a footprint: the automatic harness of each function with a
# footprint fails closed at its start, also when no input meets the function's precondition, where
# nothing failed before and the function was reported verified. The functions without a footprint
# keep their verdicts.
rm -rf target
cargo kani autoharness -Z autoharness -Z aliasing-checks -Z aliasing-footprints \
    -Z function-contracts -j 1
