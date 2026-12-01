#!/bin/bash
# Run soteria-rust on one file inside the soteria-eval container and print one CSV row:
#   id,verdict,detail,secs,maxrss_kb,exit,fuel_warning
# Usage: run_one.sh <id> <logfile> <file.rs> [soteria-rust exec flags...]
# Limits: 8 GiB address space, 600 s wall clock.
source /work/docker/env.sh
ID=$1 LOG=$2 F=$3; shift 3
mkdir -p "$(dirname "$LOG")"
W=$(mktemp -d /tmp/sot.XXXX)
# The frontend writes <file>.ullbc next to the source, so two jobs on the same file race.
# Files without relative modules are run from a private copy.
if ! grep -q '#\[path' "$F"; then cp "$F" "$W/"; F="$W/$(basename "$F")"; fi
cd "$(dirname "$F")"
/usr/bin/time -f "%M %e" -o "$W/time" prlimit --as=$((8*1024**3)) timeout ${TIMEOUT:-600} \
  soteria-rust exec --compact --no-color "$@" "$F" > "$W/out" 2>&1
st=$?
cp "$W/out" "$LOG"
read rss secs < <(tail -1 "$W/time")
python3 -I /work/scripts/classify.py "$W/out" "$st" > "$W/cls"
read verdict detail fuel < "$W/cls"
echo "$ID,$verdict,$detail,$secs,$rss,$st,$fuel"
rm -rf "$W"
