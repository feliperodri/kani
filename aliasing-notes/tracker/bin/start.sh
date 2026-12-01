#!/bin/bash
# Wait for the listing of the PR tree, write the lists of the harnesses #639 and #582 add, then run
# the campaign.
T=/local/home/felisous/exp/alias/tracker
until [ -f $T/LIST_DONE ]; do sleep 30; done
python3 -I - <<'PY'
import json
T = "/local/home/felisous/exp/alias/tracker"
def names(f):
    d = json.load(open(f))
    return {n for k in ("standard-harnesses", "contract-harnesses") for hs in d[k].values() for n in hs}
main, prs = names(f"{T}/list-vstd-main.json"), names(f"{T}/list-vstd-prs.json")
new = prs - main
for ch, pred in (("29", lambda n: n.startswith("boxed")), ("26", lambda n: n.startswith("rc") or "::rc::" in n)):
    hs = sorted(n for n in new if pred(n))
    open(f"{T}/lists/ch{ch}.txt", "w").write("\n".join(hs) + "\n")
rest = sorted(n for n in new if not (n.startswith("boxed") or n.startswith("rc") or "::rc::" in n))
open(f"{T}/lists/unassigned.txt", "w").write("\n".join(rest) + "\n")
PY
exec $T/bin/campaign.sh
