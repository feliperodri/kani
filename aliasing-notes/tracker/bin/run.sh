#!/bin/bash
# run.sh <label> <flags> <tree> <harness list> [jobs]
# One `kani verify-std --exact` job over the harnesses in <harness list> (full names), in the
# verify-std worktree <tree>, with verify-std's CI flags plus <flags>. Every CBMC process is capped
# at 14 GB (13 GB when jobs > 1) and recorded (wall, peak RSS, exit) into runs/<label>/cbmc.tsv.
set -u
label=$1 flags=$2 tree=$3 list=$4 jobs=${5:-1}
T=/local/home/felisous/exp/alias/tracker
K=${KANI:-/local/home/felisous/kani-alias-1112}
OUT=$T/runs/$label; rm -rf "$OUT"; mkdir -p "$OUT"
args=(); while read -r h; do [ -n "$h" ] && args+=(--harness "$h"); done < "$list"
export VSTD_EVAL_LOG=$OUT CBMC_REAL=/local/home/felisous/exp/alias/contracts-ghost/tools/cbmc
export CBMC_MEM_GB=$([ "$jobs" -gt 1 ] && echo 13 || echo 14)
export PATH=/local/home/felisous/exp/alias/vstd-eval/bin:/local/home/felisous/exp/alias/contracts-ghost/tools:$PATH
cd $T/$tree && rm -rf target/kani_verify_std
BUILD="$(git -C $K rev-parse --short HEAD)"
echo "label=$label flags='$flags' tree=$tree vstd=$(git rev-parse --short HEAD) kani=$BUILD harnesses=${#args[@]} jobs=$jobs start=$(date -Is)" > "$OUT/meta.txt"
/usr/bin/time -f "%e %M" -o "$OUT/total.time" prlimit --as=$((15*1024**3)) timeout ${RUN_TIMEOUT:-172800} \
  $K/scripts/kani verify-std -Z unstable-options ./library \
  -Z function-contracts -Z mem-predicates -Z float-lib -Z c-ffi -Z loop-contracts -Z quantifiers -Z stubbing \
  $flags --no-assert-contracts "${args[@]}" --exact -j $jobs --harness-timeout ${HARNESS_TIMEOUT:-1800} \
  --output-format=terse --cbmc-args --object-bits 12 > "$OUT/kani.log" 2>&1
echo "exit $? end $(date -Is)" >> "$OUT/meta.txt"
python3 -I /local/home/felisous/exp/alias/vstd-coverage/bin/parse.py "$OUT" "$BUILD" > "$OUT/results.csv" 2> "$OUT/parse.err"
