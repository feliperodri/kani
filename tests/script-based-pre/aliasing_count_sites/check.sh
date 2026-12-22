#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# The sites that count a footprint stub's placement and the proof's separate case: the placement
# check's lowering, the placement and extent checks, the gate's expression, the separate check and
# its covers, the stores that reach the escape bit, the type walks, the clause walk and the check
# of initial data (library/kani_core/verus/check_count_sites.py).

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_count_sites.py" "$root" && echo "check_count_sites: ok"
