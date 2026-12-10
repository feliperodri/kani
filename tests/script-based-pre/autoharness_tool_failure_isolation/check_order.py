#!/usr/bin/env python3
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

"""Check, from the output of a sequential `kani` run, that harnesses started after a failed one.

Usage: check_order.py <kani output> <failed harness> <peer harness>...

The output is split at the `Checking harness <name>...` lines, one part per harness. Every
harness must start exactly once. The failed harness's part must report that its model was not
prepared (`VERIFICATION:- FAILED` and `The harness was not verified.`, no success). Every peer
must start after the failed harness and be verified (`VERIFICATION:- SUCCESSFUL`, no failure):
the failure was that harness's outcome and the run went on.
"""

import re
import sys

START = re.compile(r"^Checking harness (\S+)\.\.\.$")
SUCCESS = "VERIFICATION:- SUCCESSFUL"
FAILURE = "VERIFICATION:- FAILED"
NOT_PREPARED = "The harness was not verified."


def parts(lines):
    names, bodies = [], []
    for line in lines:
        match = START.match(line)
        if match:
            names.append(match.group(1))
            bodies.append([])
        elif bodies:
            bodies[-1].append(line)
    return names, ["\n".join(body) for body in bodies]


def main():
    path, failed, peers = sys.argv[1], sys.argv[2], sys.argv[3:]
    with open(path, encoding="utf-8", errors="replace") as source:
        names, bodies = parts(source.read().splitlines())
    errors = []
    for name in [failed, *peers]:
        if names.count(name) != 1:
            errors.append(f"harness {name} started {names.count(name)} times, expected once")
    if not errors:
        failed_at = names.index(failed)
        body = bodies[failed_at]
        if FAILURE not in body or NOT_PREPARED not in body or SUCCESS in body:
            errors.append(f"{failed} is not reported as a harness whose model was not prepared")
        for peer in peers:
            at = names.index(peer)
            if at < failed_at:
                errors.append(f"{peer} started before {failed}, so it does not show the run going on")
            if SUCCESS not in bodies[at] or FAILURE in bodies[at]:
                errors.append(f"{peer} was not verified")
    print(f"{path}: harness order {', '.join(names)}")
    for error in errors:
        print(f"FAIL: {path}: {error}")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
