#!/bin/bash
# Usage: why_unknown.sh <file.rs> <harness> [kani flags...]
# Prints the aliasing-model calls on a CBMC trace to the first "unknown tag" report.
H=$2; W=$(mktemp -d /tmp/claude-why.XXXX); cp "$1" "$W/"; F="$W/$(basename "$1")"; shift 2
cd "$W"
prlimit --as=$((6*1024*1024*1024)) timeout 900 /local/home/felisous/kani-alias/scripts/kani "$F" \
  -Z aliasing-checks --harness "$H" --keep-temps "$@" >/dev/null 2>&1
G=$(ls *.out | grep -v symtab | grep "$H" | head -1)
for P in $(cbmc "$G" --show-properties 2>/dev/null | grep -o "Property kani::aliasing::report_unknown[^:]*" | cut -d' ' -f2); do
  prlimit --as=$((6*1024*1024*1024)) timeout 900 cbmc "$G" --trace --compact-trace --property "$P" \
    --object-bits 16 > trace.txt 2>&1
  grep -q "VERIFICATION FAILED" trace.txt || continue
  echo "== $P"
  grep -E "↳" trace.txt | sed -E 's/_RN[a-zA-Z0-9_]+//g; s|/local/home/felisous/.rustup/toolchains/[^/]*/lib/rustlib/src/rust/||' \
    | grep -E "aliasing_(access|new_borrow|read_outside|dealloc|end_protector|arg_tag|ret_tag|push_call|return)|report_unknown|drop_glue" \
    | tail -${TAIL:-25} | cut -c1-200
  break
done
echo "(work dir $W)"
