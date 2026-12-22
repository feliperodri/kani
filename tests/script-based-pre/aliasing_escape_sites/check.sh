#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# The ungated mode's gate fails closed where a pointer into an allocation of a footprint stub's
# call was stored in memory before it (the escape bit). This checks on the source that every
# store of a pointer in memory, and every conversion of one into a union value, reaches the bit
# (library/kani_core/verus/check_escape_sites.py).

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_escape_sites.py" "$root" && echo "check_escape_sites: ok"
