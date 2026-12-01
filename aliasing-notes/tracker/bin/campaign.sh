#!/bin/bash
# campaign.sh: for each challenge in challenges.tsv, a run without the aliasing checks (jobs=2),
# then with them (jobs=1); then each harness the with-run has no result for, alone. Resumable:
# a run whose meta.txt has an exit line is skipped. touch STOP to stop after the current job.
T=/local/home/felisous/exp/alias/tracker
while IFS=$'\t' read -r ch pr tree; do
  case $ch in \#*|"") continue;; esac
  for cfg in off on; do
    label=ch$ch-$cfg; [ -f $T/STOP ] && exit 0
    grep -q '^exit' $T/runs/$label/meta.txt 2>/dev/null && continue
    if [ $cfg = off ]; then $T/bin/run.sh $label "" $tree $T/lists/ch$ch.txt 2
    else $T/bin/run.sh $label "-Z aliasing-checks" $tree $T/lists/ch$ch.txt 1; fi
  done
  # Harnesses the with-run lost to an aborted job, one at a time.
  python3 -I $T/bin/missing.py $T/lists/ch$ch.txt $T/runs ch$ch-on > $T/runs/ch$ch-on.missing
  i=0
  while read -r h; do
    i=$((i+1)); l=ch$ch-on-r$(printf %03d $i); [ -f $T/STOP ] && exit 0
    grep -q '^exit' $T/runs/$l/meta.txt 2>/dev/null && continue
    echo "$h" > $T/runs/$l.list; RUN_TIMEOUT=3600 $T/bin/run.sh $l "-Z aliasing-checks" $tree $T/runs/$l.list 1
  done < $T/runs/ch$ch-on.missing
done < $T/challenges.tsv
echo DONE > $T/CAMPAIGN_DONE
