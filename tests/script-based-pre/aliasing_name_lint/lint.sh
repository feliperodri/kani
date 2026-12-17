#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
# The aliasing checks and the contracts must not recognize Kani's own code by a name that user
# code can write: every comparison of a name in their code has a written reason, and a new one
# without a reason fails (scripts/aliasing-name-lint.py).

here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/../../../scripts/aliasing-name-lint.py"
