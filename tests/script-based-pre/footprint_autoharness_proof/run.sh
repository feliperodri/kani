#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# An automatic harness of a function with a footprint is not a footprint proof, so it fails
# closed at its start instead of verifying.
kani autoharness -Z autoharness -Z aliasing-checks -Z aliasing-footprints -Z function-contracts \
  -Z stubbing -Z unstable-options --output-format=regular wrong_footprint.rs
