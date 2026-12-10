#!/usr/bin/env bash
# Copyright Kani Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT

# A failure of a tool that prepares one harness's model for CBMC (goto-instrument, goto-cc) must
# be that harness's outcome, never the end of the run: the other harnesses are still verified, the
# summary counts the failed harness, and the `--export-json` document is finalized with the failed
# harness recorded (CRASHED with the tool's exit status, or OUT_OF_MEMORY when the tool reports an
# allocation failure or is killed like by a memory cap). The failed harness is never reported as a
# success. Before the fix, the first failing goto-instrument aborted `kani` and `kani autoharness`
# with "goto-instrument exited with status ...", and the export was left INCOMPLETE.
#
# The fake tools in fake-bin/ run the real ones, except for the models that contain the function
# `fails_in_goto_instrument` (goto-instrument), for the harness `check_marker` (goto-cc), or for
# the contract instrumentation of the contract harness `check_dfcc_fails` (goto-instrument --dfcc).
#
# Kani runs the harnesses of one file from the last one in the file to the first. In both fixtures a
# verified harness comes before the failing one in the file, so in every sequential run below it
# starts after the failure; `check_order.py` checks that from the output.

set -eu
set -o pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="$(cd "${SCRIPT_DIR}/../../.." && pwd)"
VALIDATOR="${REPO_DIR}/scripts/validate_json_export.py"
CHECK_EXPORT="${SCRIPT_DIR}/check_export.py"
CHECK_ORDER="${SCRIPT_DIR}/check_order.py"

FAKE_REAL_GOTO_INSTRUMENT="$(command -v goto-instrument)"
FAKE_REAL_GOTO_CC="$(command -v goto-cc)"
FAKE_REAL_CBMC="$(command -v cbmc)"
export FAKE_REAL_GOTO_INSTRUMENT FAKE_REAL_GOTO_CC FAKE_REAL_CBMC
export FAKE_MARKER=fails_in_goto_instrument
FAKE_PATH="${SCRIPT_DIR}/fake-bin:${PATH}"

# Kani writes its intermediate files next to the source: run on a copy.
WORK_DIR="$(mktemp -d)"
trap 'rm -rf "${WORK_DIR}"' EXIT
cp "${SCRIPT_DIR}/fixture.rs" "${SCRIPT_DIR}/contract_fixture.rs" "${WORK_DIR}/"
cd "${WORK_DIR}"

fail() {
    echo "FAIL: $1"
    if [[ -n "${2:-}" ]] && [[ -f "$2" ]]; then
        echo "--- $2 ---"
        cat "$2"
    fi
    exit 1
}

# run <log> <expected exit: zero|nonzero> <command...>
run() {
    local log="$1" expected_exit="$2"
    shift 2
    set +e
    "$@" > "${log}" 2>&1
    local code=$?
    set -e
    if [[ "${expected_exit}" == "zero" ]] && [[ ${code} -ne 0 ]]; then
        fail "expected exit status 0, got ${code}: $*" "${log}"
    fi
    if [[ "${expected_exit}" == "nonzero" ]] && [[ ${code} -eq 0 ]]; then
        fail "a run with a failed harness exited 0: $*" "${log}"
    fi
    if grep -q "panicked" "${log}"; then
        fail "the driver panicked: $*" "${log}"
    fi
}

expect_line() {
    grep -Fq -- "$2" "$1" || fail "expected the output to contain: $2" "$1"
}

expect_count() {
    local count
    count="$(grep -Fc -- "$3" "$1" || true)"
    [[ "${count}" -eq "$2" ]] || fail "expected $2 lines that contain '$3', got ${count}" "$1"
}

check_export() {
    local export_file="$1"
    shift
    python3 "${VALIDATOR}" "${export_file}" > validator.log 2>&1 ||
        fail "the export does not validate: ${export_file}" validator.log
    python3 "${CHECK_EXPORT}" "${export_file}" "$@" > check.log 2>&1 ||
        fail "unexpected harness outcomes in ${export_file}" check.log
}

# check_order <log> <failed harness> <peer>...: in a sequential run, every peer started after the
# failed harness and was verified.
check_order() {
    local log="$1"
    shift
    python3 "${CHECK_ORDER}" "${log}" "$@" > order.log 2>&1 ||
        fail "no verified harness started after the failed one in ${log}" order.log
}

MANUAL_PASS=(check_before=SUCCESS check_after=SUCCESS)

# Control: with the real tools, every harness verifies, so the failures below are the fakes'.
run control.log zero kani fixture.rs -Z export-json --export-json control.json
expect_line control.log "Complete - 3 successfully verified harnesses, 0 failures, 3 total."
check_export control.json "${MANUAL_PASS[@]}" check_marker=SUCCESS
echo "PASS: with the real tools every harness verifies"

# goto-instrument crashes (exit status 6) on check_marker's model.
run status.log nonzero env PATH="${FAKE_PATH}" FAKE_MODE=status \
    kani fixture.rs -Z export-json --export-json status.json
expect_line status.log "fake goto-instrument: failing on purpose"
expect_line status.log "goto-instrument failed with status 6"
expect_line status.log "Verification failed for - check_marker"
expect_line status.log "Complete - 2 successfully verified harnesses, 1 failures, 3 total."
expect_count status.log 2 "VERIFICATION:- SUCCESSFUL"
expect_count status.log 1 "VERIFICATION:- FAILED"
check_export status.json "${MANUAL_PASS[@]}" "check_marker=CRASHED:6:goto-instrument"
check_order status.log check_marker check_before
echo "PASS: a goto-instrument crash is its harness's outcome (CRASHED, status 6) and the run goes on"

# goto-instrument reports that an allocation failed (CBMC's "Out of memory", exit status 6).
run oom.log nonzero env PATH="${FAKE_PATH}" FAKE_MODE=oom \
    kani fixture.rs -Z export-json --export-json oom.json
expect_line oom.log "goto-instrument ran out of memory"
expect_line oom.log "Complete - 2 successfully verified harnesses, 1 failures, 3 total."
check_export oom.json "${MANUAL_PASS[@]}" check_marker=OUT_OF_MEMORY
check_order oom.log check_marker check_before
echo "PASS: a goto-instrument out-of-memory report is its harness's outcome (OUT_OF_MEMORY)"

# The same under --verbose, where the tool's output is shown as it runs.
run oom-verbose.log nonzero env PATH="${FAKE_PATH}" FAKE_MODE=oom \
    kani fixture.rs --verbose -Z export-json --export-json oom-verbose.json
expect_line oom-verbose.log "Out of memory"
expect_line oom-verbose.log "goto-instrument ran out of memory"
check_export oom-verbose.json "${MANUAL_PASS[@]}" check_marker=OUT_OF_MEMORY
check_order oom-verbose.log check_marker check_before
echo "PASS: the out-of-memory report is seen under --verbose"

# goto-instrument is killed by SIGKILL (like by the kernel's OOM killer), under --quiet.
run sigkill.log nonzero env PATH="${FAKE_PATH}" FAKE_MODE=sigkill \
    kani fixture.rs --quiet -Z export-json --export-json sigkill.json
check_export sigkill.json "${MANUAL_PASS[@]}" check_marker=OUT_OF_MEMORY
echo "PASS: a goto-instrument killed by SIGKILL is its harness's outcome (OUT_OF_MEMORY, --quiet)"

# kani autoharness, with parallel jobs and terse output as in large runs: the automatic harness of
# `fails_in_goto_instrument` and the manual check_marker fail, every other harness verifies.
run autoharness.log nonzero env PATH="${FAKE_PATH}" FAKE_MODE=status \
    kani autoharness -Z autoharness fixture.rs --jobs 2 --output-format=terse \
    -Z export-json --export-json autoharness.json
expect_line autoharness.log "goto-instrument failed with status 6"
expect_line autoharness.log "Complete - 2 successfully verified harnesses, 1 failures, 3 total."
expect_line autoharness.log "Complete - 2 successfully verified functions, 1 failures, 3 total."
check_export autoharness.json "${MANUAL_PASS[@]}" "check_marker=CRASHED:6:goto-instrument" \
    verified_before=SUCCESS verified_after=SUCCESS \
    "fails_in_goto_instrument=CRASHED:6:goto-instrument"
echo "PASS: kani autoharness --jobs 2 verifies the other harnesses and finalizes the export"

# The same with -Z aliasing-checks, the configuration in which goto-instrument runs out of memory on
# the contract harnesses of core (KANI-BUG-007): the out-of-memory harnesses are OUT_OF_MEMORY,
# never a success, and the other harnesses are verified with the aliasing checks.
run autoharness-aliasing.log nonzero env PATH="${FAKE_PATH}" FAKE_MODE=oom \
    kani autoharness -Z autoharness fixture.rs --jobs 2 --output-format=terse -Z aliasing-checks \
    -Z export-json --export-json autoharness-aliasing.json
expect_line autoharness-aliasing.log "goto-instrument ran out of memory"
expect_line autoharness-aliasing.log "Complete - 2 successfully verified harnesses, 1 failures, 3 total."
expect_line autoharness-aliasing.log "Complete - 2 successfully verified functions, 1 failures, 3 total."
check_export autoharness-aliasing.json "${MANUAL_PASS[@]}" check_marker=OUT_OF_MEMORY \
    verified_before=SUCCESS verified_after=SUCCESS fails_in_goto_instrument=OUT_OF_MEMORY
echo "PASS: with -Z aliasing-checks, an out-of-memory goto-instrument is its harness's outcome"

# goto-cc fails to specialize the model to check_marker.
run goto-cc.log nonzero env PATH="${FAKE_PATH}" FAKE_MODE=pass FAKE_GOTO_CC_MARKER=check_marker \
    kani fixture.rs -Z export-json --export-json goto-cc.json
expect_line goto-cc.log "fake goto-cc: failing on purpose"
expect_line goto-cc.log "goto-cc failed with status 1"
expect_line goto-cc.log "Complete - 2 successfully verified harnesses, 1 failures, 3 total."
check_export goto-cc.json "${MANUAL_PASS[@]}" "check_marker=CRASHED:1:goto-cc"
check_order goto-cc.log check_marker check_before
echo "PASS: a goto-cc failure is its harness's outcome (CRASHED, status 1)"

# The contract instrumentation (goto-instrument --dfcc) of the contract harness check_dfcc_fails
# fails, with and without the aliasing checks (with them, DFCC runs out of memory on contract
# harnesses of core), in each of the three ways: a crash (exit status 6), an out-of-memory report,
# and SIGKILL. The failure is that harness's outcome, CBMC never runs on its model, and the other
# contract harness and the plain harness, which both start after the failure, are verified and
# exported.
CONTRACT_PASS=(check_halve=SUCCESS check_plain=SUCCESS)
for arm in default aliasing; do
    flags=(-Z function-contracts)
    if [[ "${arm}" == "aliasing" ]]; then
        flags+=(-Z aliasing-checks)
    fi
    run "dfcc-${arm}-control.log" zero kani contract_fixture.rs "${flags[@]}" \
        -Z export-json --export-json "dfcc-${arm}-control.json"
    expect_line "dfcc-${arm}-control.log" "Complete - 3 successfully verified harnesses, 0 failures, 3 total."
    check_export "dfcc-${arm}-control.json" "${CONTRACT_PASS[@]}" check_dfcc_fails=SUCCESS
    echo "PASS: (${arm}) with the real tools every contract harness verifies"
    for mode_outcome in "status=CRASHED:6:goto-instrument" "oom=OUT_OF_MEMORY" "sigkill=OUT_OF_MEMORY"; do
        mode="${mode_outcome%%=*}"
        outcome="${mode_outcome#*=}"
        log="dfcc-${arm}-${mode}.log"
        rm -f induced.log cbmc-calls.log
        run "${log}" nonzero env PATH="${FAKE_PATH}" FAKE_STEP=dfcc FAKE_MODE="${mode}" \
            FAKE_DFCC_MARKER=check_dfcc_fails FAKE_LOG="${WORK_DIR}/induced.log" \
            FAKE_CBMC_LOG="${WORK_DIR}/cbmc-calls.log" \
            kani contract_fixture.rs "${flags[@]}" -Z export-json --export-json "dfcc-${arm}-${mode}.json"
        expect_line "${log}" "Verification failed for - check_dfcc_fails"
        expect_line "${log}" "Complete - 2 successfully verified harnesses, 1 failures, 3 total."
        check_export "dfcc-${arm}-${mode}.json" "${CONTRACT_PASS[@]}" "check_dfcc_fails=${outcome}"
        check_order "${log}" check_dfcc_fails check_halve check_plain
        [[ -f induced.log ]] && [[ "$(wc -l < induced.log)" -eq 1 ]] ||
            fail "expected exactly one induced --dfcc failure" "${log}"
        [[ -f cbmc-calls.log ]] && [[ "$(wc -l < cbmc-calls.log)" -eq 2 ]] ||
            fail "expected CBMC to run once on each of the 2 other harnesses' models" cbmc-calls.log
        if grep -Fxq -- "$(cat induced.log)" cbmc-calls.log; then
            fail "CBMC ran on the model whose preparation failed" cbmc-calls.log
        fi
        echo "PASS: (${arm}) goto-instrument --dfcc ${mode} on a contract harness is its outcome (${outcome%%:*}); CBMC never runs on its model"
    done
done
