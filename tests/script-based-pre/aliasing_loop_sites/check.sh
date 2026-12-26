#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# The sites that the ungated mode's loops with contracts and `kani::alias` predicates rest on: Kani's
# state outside the loops' havoc, the head's writes, the proof's marks, the loops' encoding, the
# clauses' purity, and the predicates' contexts, latches and tags
# (library/kani_core/verus/check_loop_sites.py).

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_loop_sites.py" "$root" && echo "check_loop_sites: ok"
