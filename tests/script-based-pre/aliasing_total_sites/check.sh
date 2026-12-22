#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# A footprint stub's run never stops without a report: the models of a stub's actions and of
# forgetting, and the library functions they call, never assume; the stop of a run at an exposure
# its slots cannot follow happens only before the first stub, and such an exposure into the
# tracked allocation fails the gate closed (library/kani_core/verus/check_total_sites.py).

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_total_sites.py" "$root" && echo "check_total_sites: ok"
