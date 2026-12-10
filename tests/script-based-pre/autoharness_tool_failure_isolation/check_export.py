#!/usr/bin/env python3
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

"""Check the outcome of every harness of a terminal `--export-json` document.

Usage: check_export.py <export.json> <name>=<expectation>...

Every harness of the document must be named exactly once, and the run must be COMPLETE (every
selected harness has an entry). An expectation is one of
    SUCCESS                       outcome COMPLETED with verdict SUCCESS
    OUT_OF_MEMORY                 outcome OUT_OF_MEMORY
    CRASHED:<code>:<substring>    outcome CRASHED with that exit status, and a message that
                                  contains <substring>
"""

import json
import sys


def check_outcome(name, outcome, expectation):
    kind = outcome.get("kind")
    if expectation == "SUCCESS":
        if kind != "COMPLETED" or outcome.get("verdict") != "SUCCESS":
            return f"{name}: expected a successful verification, got {outcome}"
    elif expectation == "OUT_OF_MEMORY":
        if kind != "OUT_OF_MEMORY":
            return f"{name}: expected OUT_OF_MEMORY, got {outcome}"
    elif expectation.startswith("CRASHED:"):
        _, code, substring = expectation.split(":", 2)
        if kind != "CRASHED" or outcome.get("code") != int(code):
            return f"{name}: expected CRASHED with code {code}, got {outcome}"
        if substring not in (outcome.get("message") or ""):
            return f"{name}: expected a message that contains {substring!r}, got {outcome}"
    else:
        return f"{name}: unknown expectation {expectation}"
    return None


def main():
    path, specs = sys.argv[1], sys.argv[2:]
    with open(path, encoding="utf-8") as source:
        export = json.load(source)
    expected = dict(spec.split("=", 1) for spec in specs)
    errors = []
    if export.get("run_state") != "COMPLETE":
        errors.append(f"run_state is {export.get('run_state')!r}, not 'COMPLETE'")
    harnesses = export.get("harnesses", [])
    names = [harness["name"] for harness in harnesses]
    if sorted(names) != sorted(expected):
        errors.append(f"harnesses {sorted(names)}, expected {sorted(expected)}")
    for harness in harnesses:
        name = harness["name"]
        if name in expected:
            error = check_outcome(name, harness["outcome"], expected[name])
            if error:
                errors.append(error)
    summary = export.get("summary", {})
    if summary.get("total") != len(expected):
        errors.append(f"summary.total is {summary.get('total')}, expected {len(expected)}")
    successes = sum(1 for spec in expected.values() if spec == "SUCCESS")
    if summary.get("successful") != successes:
        errors.append(f"summary.successful is {summary.get('successful')}, expected {successes}")
    for error in errors:
        print(f"FAIL: {path}: {error}")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
