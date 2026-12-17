#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Verus proves the footprint monitor's `watched_fp_after_call_*` against `theorem_after_call`; this checks which
# functions of Kani's library call them (library/kani_core/verus/check_after_call_sites.py): every access,
# deallocation, protector end and new borrow of the monitor goes through its `fp_after_call_*` hook. It
# fails if `watched_fp_event` skips `fp_after_call_event`: a stub's events then leave the byte untouched.

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_after_call_sites.py" "$root/library/kani_core/src"
