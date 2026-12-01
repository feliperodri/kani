#!/bin/bash
# Usage: run_one.sh <kani-repo> <ported-dir> <relative file> <compile flags...>
# Prints one CSV row: file,kani,kani_secs,miri_tb,miri_sb
# Kani: -Z aliasing-checks, 900 s and 12 GB. Miri: the test's own flags (minus the implicit-writes
# variant), with -Zmiri-tree-borrows added for the Tree Borrows run and removed for the Stacked
# Borrows run. Only the exact -Zmiri-tree-borrows flag is stripped, so variants such as
# -Zmiri-tree-borrows-no-precise-interior-mut reach Miri.
KANI_REPO=$1 PORTED=$(cd "$2" && pwd) REL=$3; shift 3
FLAGS=$(printf '%s\n' "$@" | grep '^-Z' | grep -v -x -e '-Zmiri-tree-borrows' -e '-Zmiri-tree-borrows-implicit-writes' | tr '\n' ' ')
F="$PORTED/$REL"
W=$(mktemp -d /tmp/claude-miri-corpus.XXXX)
start=$(date +%s.%N)
k=$(cd "$W" && prlimit --as=$((12*1024*1024*1024)) timeout 900 "$KANI_REPO/scripts/kani" "$F" \
      -Z aliasing-checks --default-unwind 10 2>&1); kstatus=$?
ksecs=$(awk "BEGIN{print $(date +%s.%N) - $start}")
if [ $kstatus -eq 124 ]; then kr=TIMEOUT
elif grep -q "VERIFICATION:- SUCCESSFUL" <<<"$k"; then kr=pass
elif grep -q "VERIFICATION:- FAILED" <<<"$k"; then
  failed=$(sed -n '/^Failed Checks:/p' <<<"$k")
  if grep -q "(aliasing checks)" <<<"$failed"; then kr=UB
  elif grep -q "aliasing checks do not\|aliasing checks cannot" <<<"$k"; then kr=UNKNOWN
  elif grep -q "unwinding assertion" <<<"$failed"; then kr=UNWIND
  elif grep -q "is not currently supported by Kani\|unsupported" <<<"$failed"; then kr=UNSUPPORTED
  else kr=FAIL_OTHER; fi
elif grep -q "error\[E\|error:" <<<"$k"; then kr=COMPILE_ERROR
else kr=ERROR; fi
printf '%s\n' "$k" > "$W/kani.out"
mkdir -p "$W/c/src"
cat > "$W/c/Cargo.toml" <<TOML
[package]
name = "t"
version = "0.0.0"
edition = "2024"
[[bin]]
name = "t"
path = "$F"
TOML
# Miri verdict: UB, pass (exit 0), or ERROR (anything else: build failure, unsupported, panic).
m() {
  out=$(cd "$W/c" && MIRIFLAGS="$1" prlimit --as=$((4*1024*1024*1024)) timeout 900 \
        cargo +nightly-2026-10-21 miri run -q 2>&1 >/dev/null); st=$?
  printf '%s\n' "$out" > "$W/miri.$2"
  if grep -q "Undefined Behavior" <<<"$out"; then echo UB
  elif [ $st -eq 0 ]; then echo pass
  elif [ $st -eq 124 ]; then echo TIMEOUT
  else echo ERROR; fi
}
tb=$(m "-Zmiri-tree-borrows $FLAGS" tb); sb=$(m "$FLAGS" sb)
mkdir -p "$PORTED/../logs/$(dirname "$REL")"; cp "$W/kani.out" "$PORTED/../logs/$REL.kani"; cp "$W/miri.tb" "$PORTED/../logs/$REL.miri-tb"; cp "$W/miri.sb" "$PORTED/../logs/$REL.miri-sb"
echo "$REL,$kr,$ksecs,$tb,$sb"
rm -rf "$W"
