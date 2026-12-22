#!/usr/bin/env python3
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Lists every comparison of a name in the aliasing checks' and the contracts' code: names of
variables (`var_debug_info`), of crates, of paths and symbols, and literal names compared with
attributes. User code can write any name, so Kani must never recognize its own code by one alone;
each comparison found here needs a written reason in `scripts/aliasing-name-lint.txt` (one line
per comparison: file, the line's text, the reason, separated by tabs). The lint fails on a
comparison without a reason, and on a reason whose line no longer exists.

usage: aliasing-name-lint.py [--list]   (--list prints every comparison with its reason)
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWLIST = os.path.join(ROOT, "scripts", "aliasing-name-lint.txt")

# The aliasing checks, the contracts (function and loop contracts, footprints), their codegen and
# hooks, Kani's recognition of its own functions and attributes, and the driver's ungated record.
FILES = [
    "kani-compiler/src/kani_middle/transform/check_aliasing.rs",
    "kani-compiler/src/kani_middle/transform/contracts.rs",
    "kani-compiler/src/kani_middle/transform/loop_contracts.rs",
    "kani-compiler/src/kani_middle/attributes.rs",
    "kani-compiler/src/kani_middle/kani_functions.rs",
    "kani-compiler/src/codegen_cprover_gotoc/codegen/contract.rs",
    "kani-compiler/src/codegen_cprover_gotoc/codegen/function.rs",
    "kani-compiler/src/codegen_cprover_gotoc/codegen/statement.rs",
    "kani-compiler/src/codegen_cprover_gotoc/context/current_fn.rs",
    "kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs",
    "kani-compiler/src/kani_middle/clause_exits.rs",
    "kani-driver/src/harness_runner.rs",
]

NAME = r"(?:name|trimmed_name|mangled_name|item_name|def_path_str|crate_name|get_opt_name)"
PATTERNS = [
    # Names of crates.
    r"\bcrate_name\s*\(",
    r"\.krate\(\)\.name\b",
    r"\bkrate\.name\b",
    # Names of MIR variables.
    r"\bvar_debug_info\b",
    r"\b(?:info|var_info)\.name\b",
    # Printed paths, symbols and path segments, compared or matched.
    r"\.%s\s*\([^)]*\)\s*(?:==|!=)" % NAME,
    r"\.%s\s*\([^)]*\)\s*\.\s*(?:as_str\s*\(\)\s*(?:==|!=)|starts_with|ends_with|contains|strip_prefix|strip_suffix)" % NAME,
    r"matches!\s*\(\s*[\w.]*%s\s*\(" % NAME,
    r"\bdef_path_str\s*\(",
    r"\bget_opt_name\s*\(",
    r"\binstance_name\s*(?:==|!=)",
    # A name held in a variable, compared with a literal.
    r"\b\w*name\w*\s*(?:\.\s*as_str\s*\(\s*\))?\s*(?:==|!=)\s*\"",
    r"\b\w*name\w*\s*\.\s*(?:starts_with|ends_with|contains|strip_prefix|strip_suffix)\s*\(\s*[\"&]",
    # A name compared with an optional literal (`intrinsic_name(..) == Some("..")`).
    r"\b\w*name\w*\b[^;]*?(?:==|!=)\s*Some\(\s*\"",
    # Literal names compared with attribute values or symbols.
    r"Symbol::intern\(\s*\"",
    r"\bmarker\s*(?:==|\.as_str\(\)\s*==)",
]
REGEX = re.compile("|".join("(?:%s)" % p for p in PATTERNS))


def comparisons():
    found = []
    for rel in FILES:
        path = os.path.join(ROOT, rel)
        with open(path) as f:
            for number, line in enumerate(f, 1):
                text = line.strip()
                if text.startswith("//") or not REGEX.search(text):
                    continue
                found.append((rel, text, number))
    return found


def allowlist():
    reasons = {}
    with open(ALLOWLIST) as f:
        for number, line in enumerate(f, 1):
            line = line.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) != 3 or not parts[2].strip():
                sys.exit(f"{ALLOWLIST}:{number}: expected `file<TAB>line<TAB>reason`")
            reasons[(parts[0], parts[1].strip())] = parts[2].strip()
    return reasons


def main():
    found = comparisons()
    reasons = allowlist()
    missing = [(rel, text, number) for rel, text, number in found if (rel, text) not in reasons]
    seen = {(rel, text) for rel, text, _ in found}
    stale = [key for key in reasons if key not in seen]
    if "--list" in sys.argv:
        for rel, text, number in found:
            print(f"{rel}:{number}: {text}\n    {reasons.get((rel, text), 'NO REASON')}")
    for rel, text, number in missing:
        print(f"{rel}:{number}: a name comparison without a reason: {text}")
    for rel, text in stale:
        print(f"{rel}: a reason for a line that no longer exists: {text}")
    if missing or stale:
        print(f"aliasing name lint: {len(missing)} comparisons without a reason, {len(stale)} stale "
              f"reasons (add or update them in scripts/aliasing-name-lint.txt)")
        return 1
    print(f"aliasing name lint: {len(found)} name comparisons, each with a reason")
    return 0


if __name__ == "__main__":
    sys.exit(main())
