#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# The stub soundness proof takes every access, retag, deallocation and protector end that the
# aliasing checks see to go through the watched-tag monitor's reviewed wrappers, with their hooks
# in order. This checks it on the source (library/kani_core/verus/check_event_sites.py): from the
# compiler's lowering of actions to the library, every event action reaches a wrapper of its
# kind, and nothing else reaches one.

here=$(cd "$(dirname "$0")" && pwd)
root="$here/../../.."
python3 "$root/library/kani_core/verus/check_event_sites.py" "$root" && echo "check_event_sites: ok"
