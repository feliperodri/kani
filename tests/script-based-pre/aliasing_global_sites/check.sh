#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# The ungated mode's gate fails closed where a pointer of a footprint stub's call points into a
# global of the program. This checks on the source that the answer covers every global and that
# the gate checks it (library/kani_core/verus/check_global_sites.py).

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_global_sites.py" "$root" && echo "check_global_sites: ok"
