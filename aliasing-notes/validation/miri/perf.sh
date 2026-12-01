#!/bin/bash
# Usage: perf.sh <kani-repo> <litmus.rs>...
# For each harness: wall time, CBMC program steps and VCCs, without and with -Z aliasing-checks.
KANI_REPO=$1; shift
WORK=$(mktemp -d /tmp/claude-alias-perf.XXXX)
run() {
  local start end out
  start=$(date +%s.%N)
  out=$(cd "$WORK" && timeout 900 "$KANI_REPO/scripts/kani" "$1" $2 --verbose 2>&1)
  end=$(date +%s.%N)
  local steps vccs
  steps=$(grep -o "size of program expression: [0-9]*" <<<"$out" | grep -o "[0-9]*$" | tail -1)
  vccs=$(grep -o "Generated [0-9]* VCC" <<<"$out" | grep -o "[0-9]*" | tail -1)
  printf "%6.1fs %7s steps %5s vccs" "$(python3 -c "print($end - $start)")" "${steps:-?}" "${vccs:-?}"
}
for f in "$@"; do
  printf "%-32s base: %s | aliasing: %s\n" "$(basename "$f" .rs)" "$(run "$f" "")" "$(run "$f" "-Z aliasing-checks")"
done
rm -rf "$WORK"
