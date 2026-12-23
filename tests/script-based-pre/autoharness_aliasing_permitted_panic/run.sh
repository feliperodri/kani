#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# The automatic harness of a function with `panics_if` checks a contract that permits a panic: a
# loop clause there that panics would end the execution without a failure, so the function's
# loop contract fails closed, as in a `proof_for_contract` harness.
kani autoharness -Z autoharness -Z aliasing-checks -Z function-contracts -Z loop-contracts -Z unstable-options --output-format=regular --exclude-pattern main panics_if_loop_clause.rs --cbmc-args --object-bits 12
