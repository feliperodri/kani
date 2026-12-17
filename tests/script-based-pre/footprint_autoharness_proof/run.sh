#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# An automatic harness of a function with a footprint is not a footprint proof: the function's
# check closure runs outside a proof's call of the function, where the footprint is not checked,
# so the harness fails closed instead of verifying.
kani autoharness -Z autoharness -Z aliasing-checks -Z aliasing-footprints -Z function-contracts \
  -Z stubbing -Z unstable-options --output-format=regular wrong_footprint.rs
