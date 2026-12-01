#!/bin/bash
# Usage: compare.sh <kani-repo> <litmus.rs>...
# Prints: name | kani -Z aliasing-checks | miri tree borrows | miri stacked borrows
KANI_REPO=$1; shift
WORK=$(mktemp -d /tmp/claude-alias-cmp.XXXX)
cd "$WORK" && cargo +nightly-2026-10-21 new -q --vcs none miri_crate >/dev/null 2>&1
for f in "$@"; do
  name=$(basename "$f" .rs)
  k=$(cd "$WORK" && timeout 600 "$KANI_REPO/scripts/kani" "$f" -Z aliasing-checks 2>&1)
  if grep -q "VERIFICATION:- SUCCESSFUL" <<<"$k"; then kr=pass
  elif grep -q "VERIFICATION:- FAILED" <<<"$k"; then
    failed=$(grep "^Failed Checks:" <<<"$k")
    if grep -q "(aliasing checks)" <<<"$failed"; then kr="FAIL(alias)"
    elif grep -q "aliasing checks do not" <<<"$k"; then kr="UNKNOWN"
    elif grep -q "track at most" <<<"$failed"; then kr="OVERFLOW"
    else kr="FAIL(other)"; fi
  else kr=error; fi
  cp "$f" "$WORK/miri_crate/src/main.rs"
  m() { (cd "$WORK/miri_crate" && MIRIFLAGS="$1" timeout 600 cargo +nightly-2026-10-21 miri run -q 2>&1 >/dev/null) | grep -q "Undefined Behavior" && echo UB || echo ok; }
  printf "%-32s kani=%-12s miri-tb=%-3s miri-sb=%s\n" "$name" "$kr" "$(m -Zmiri-tree-borrows)" "$(m '')"
done
rm -rf "$WORK"
