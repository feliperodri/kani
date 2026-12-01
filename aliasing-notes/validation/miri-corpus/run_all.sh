#!/bin/bash
# Usage: run_all.sh <kani-repo> <jobs> > results.csv
D=$(cd "$(dirname "$0")" && pwd)
echo "file,kani,kani_secs,miri_tb,miri_sb"
python3 -I -c '
import csv,sys
for r in csv.DictReader(open(sys.argv[1])):
    print(r["file"] + "\t" + r["compile_flags"])' "$D/ported/manifest.csv" |
while IFS=$'\t' read -r rel flags; do printf '%s\0' "$rel $flags"; done |
xargs -0 -P "$2" -I{} bash -c 'set -- {}; exec "'"$D"'/run_one.sh" "'"$1"'" "'"$D"'/ported" "$@"'
