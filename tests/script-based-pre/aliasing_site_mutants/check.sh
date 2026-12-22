#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Every plausible edit that would weaken the ungated mode's gate fails one of the site checks
# (library/kani_core/verus/site_mutants.py).

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/site_mutants.py" "$root"
