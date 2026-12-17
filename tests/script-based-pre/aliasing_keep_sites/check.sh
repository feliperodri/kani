#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Verus proves the keep's functions of the footprint monitor (`watched_fp_keep_new`,
# `watched_fp_keep_verdict`) against the stub soundness proof's keep; this checks how Kani's library
# calls them (library/kani_core/verus/check_keep_sites.py): the stub's keep and the proof's end
# check of a kept pointer go through them, with the same declared node, and nothing else makes the
# keep's new borrow.

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_keep_sites.py" "$root/library/kani_core/src"
