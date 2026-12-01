#!/bin/bash
# Usage: run_jobs.sh <jobs.tsv> <out.csv> <logdir>   (inside the container)
# Runs at most 2 jobs in parallel; skips ids already in out.csv so a run can be resumed.
JOBS=$1 OUT=$2 LOGS=$3
[ -f "$OUT" ] || echo "id,verdict,detail,secs,maxrss_kb,exit,fuel" > "$OUT"
python3 -I -c '
import csv,sys
done={r["id"] for r in csv.DictReader(open(sys.argv[2]))}
for l in open(sys.argv[1]):
    i=l.split("\t")[0]
    if i not in done: sys.stdout.write(l)' "$JOBS" "$OUT" |
while IFS=$'\t' read -r id file flags; do printf '%s\0' "$id"$'\t'"$file"$'\t'"$flags"; done |
xargs -0 -P 2 -I{} bash -c 'IFS=$'"'"'\t'"'"' read -r id file flags <<<"$1"; row=$(/work/scripts/run_one.sh "$id" "'"$LOGS"'/$id.log" "$file" $flags); flock "'"$OUT"'" -c "echo \"$row\" >> \"'"$OUT"'\""' _ {}
echo DONE >> "$OUT.done"
