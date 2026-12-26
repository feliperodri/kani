#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# The ungated mode lifts the gate of footprints with keeps, frees and static items on premises
# that no proof reads. This checks them on the source: the macros' walks of the items, the
# keeps' sources, kinds, nodes and records, the frees' saves, drops and deallocations, the
# statics' bindings and tags, and the gate check of these items together with a loop with a
# contract, a `kani::alias` predicate or recursion
# (library/kani_core/verus/check_item_kind_sites.py).

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_item_kind_sites.py" "$root" && echo "check_item_kind_sites: ok"
