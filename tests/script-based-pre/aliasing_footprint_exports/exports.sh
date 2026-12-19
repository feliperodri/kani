#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# The SARIF and JSON exports give the reason of a failure that no failed property records: a
# footprint proof in which no execution runs the check, and a footprint stub's call that an
# execution reaches and none returns from.
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

kani exports.rs -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing \
    -Z unstable-options -Z export-json --export-json "$out/run.json" --sarif "$out/run.sarif" \
    --harness clause_only --harness check_get --harness after_call \
    --cbmc-args --object-bits 12 > "$out/kani.log" 2>&1 || true
grep -E '^Complete - ' "$out/kani.log"

python3 - "$out/run.sarif" "$out/run.json" <<'PY'
import json, sys

PROOF = "kani.aliasing.footprint_proof_unchecked"
STUB = "kani.aliasing.footprint_stub_vacuous"
# The proof that calls its target only inside a clause never reaches the contract check either.
VACUOUS = "kani.contract.vacuous"
sarif = json.load(open(sys.argv[1]))
run = sarif["runs"][0]
found = {(r["properties"]["harness"], r["ruleId"]) for r in run["results"]}
rules = {rule["id"] for rule in run["tool"]["driver"]["rules"]}
for harness, rule in [("clause_only", PROOF), ("after_call", STUB)]:
    assert (harness, rule) in found, (harness, rule, found)
    assert rule in rules, (rule, rules)
assert not any(h == "check_get" for h, _ in found), found
assert not any(h == "clause_only" and r == STUB for h, r in found), found
assert not any(h == "after_call" and r == PROOF for h, r in found), found
print("sarif: a result for each footprint failure")

export = json.load(open(sys.argv[2]))
harnesses = {h["name"]: h for h in export["harnesses"]}
for name, rule in [("clause_only", PROOF), ("after_call", STUB)]:
    h = harnesses[name]
    assert h["outcome"]["verdict"] == "FAILURE", h
    reasons = h["failure_reasons"]
    ours = [r for r in reasons if r["rule"] == rule]
    assert ours, reasons
    assert all(r["message"].startswith("Kani's aliasing checks cannot check") for r in ours)
    others = {r["rule"] for r in reasons if r["rule"] != rule}
    assert others == ({VACUOUS} if name == "clause_only" else set()), reasons
    print(f"json: {name} fails with the reason {rule}")
assert harnesses["clause_only"]["n_failed"] == 0, harnesses["clause_only"]
h = harnesses["check_get"]
assert h["outcome"]["verdict"] == "SUCCESS", h
assert "failure_reasons" not in h, h
print("json: check_get verifies, with no failure reasons")
PY
