#!/bin/bash
# Usage: perf_one.sh <kani-repo> <ported-dir> <relative file>
# Prints: file,off_verdict,off_secs,off_rss_kb,on_verdict,on_secs,on_rss_kb
# Kani with and without -Z aliasing-checks, 900 s and 6 GB each, --default-unwind 10.
KANI_REPO=$1 PORTED=$(cd "$2" && pwd) REL=$3
F="$PORTED/$REL"; W=$(mktemp -d /tmp/claude-miri-perf.XXXX)
run() {
  ( cd "$W" && /usr/bin/time -f "%e %M" -o "$W/time.$1" prlimit --as=$((12*1024*1024*1024)) timeout 900 \
      "$KANI_REPO/scripts/kani" "$F" --default-unwind 10 $2 > "$W/out.$1" 2>&1 ); st=$?
  if [ $st -eq 124 ]; then v=TIMEOUT
  elif grep -q "VERIFICATION:- SUCCESSFUL" "$W/out.$1"; then v=pass
  elif grep -q "VERIFICATION:- FAILED" "$W/out.$1"; then v=failed
  else v=ERROR; fi
  read secs rss < <(tail -1 "$W/time.$1")
  printf '%s,%s,%s' "$v" "$secs" "$rss"
}
off=$(run off ""); on=$(run on "-Z aliasing-checks")
echo "$REL,$off,$on"
rm -rf "$W"
