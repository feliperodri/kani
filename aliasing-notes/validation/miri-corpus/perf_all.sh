#!/bin/bash
# Usage: perf_all.sh <kani-repo> <jobs> > perf.csv
D=$(cd "$(dirname "$0")" && pwd)
echo "file,off_verdict,off_secs,off_rss_kb,on_verdict,on_secs,on_rss_kb"
python3 -I -c '
import csv,sys
for r in csv.DictReader(open(sys.argv[1])): print(r["file"])' "$D/ported/manifest.csv" |
xargs -P "$2" -I{} "$D/perf_one.sh" "$1" "$D/ported" {}
