#!/usr/bin/env bash
# Discover candidate witnesses for a disjoint Raw19 C1=0LA child.
# This does not establish a Cover. All output must be checked by Lean.
set -euo pipefail
repo="$PWD"
d="$repo/im-results/agent1-multiparent-cut/raw19-0la-0rd"
branch="${1:?supply 0LD, 1LD or 1RD}"
case "$branch" in 0LD|1LD|1RD) ;; *) echo "unsupported branch" >&2; exit 2;; esac
w="/tmp/raw19-sibling-$branch"
mkdir -p "$w"
cp "$d/"{search.cpp,explore.cpp,mine.py} "$w/"
cd "$w"
g++ -std=c++17 -O3 -I "$repo/im-results/agent32-linear-side-cycle" "$repo/im-results/agent1-multiparent-cut/discover.cpp" -o discover
g++ -std=c++17 -O3 search.cpp -o search
g++ -std=c++17 -O3 explore.cpp -o explore
env -u BB6_LATE_STATE ./discover "1RB${branch}1RC---0LC0LA------------------" 4 994 7 - - root | tee discovery.log
./search root.open first.cert first.unknown 5000 0 2>&1 | tee first.log
./search first.unknown second.cert hard.open 100000 2 2>&1 | tee second.log
# mine.py classifies finite-hole queries separately from candidate motifs.
python3 - <<'PY'
from pathlib import Path
from mine import mine
with open('motifs.tsv','w') as out,open('late.tsv','w') as late:
    for t in Path('hard.open').read_text().splitlines():
        data,hole=mine(t)
        if hole is not None:
            late.write(f'{t} {hole[0]} {hole[1]}\n')
        else:
            out.write(data[0]+'\n')
PY
./explore motif motifs.tsv motif.cert counts.open 100000 2>&1 | tee motif.log
./explore counts counts.open counts.cert phase.open 100000 2>&1 | tee counts.log
./explore phasegram phase.open phase.cert residual.tsv 100000 2>&1 | tee phase.log
python3 - "$branch" <<'PY'
from pathlib import Path
import json,sys,hashlib
def keys(name):
    return [l.split()[0] for l in Path(name).read_text().splitlines() if l.strip()]
original=keys('root.open')
buckets={f:keys(f) for f in ('first.cert','second.cert','motif.cert','counts.cert','phase.cert','late.tsv','residual.tsv')}
allkeys=[k for v in buckets.values() for k in v]
assert len(original)==len(set(original)) and len(allkeys)==len(set(allkeys))
assert set(original)==set(allkeys), 'candidate partition does not exactly match open leaves'
certs={k:len(v) for k,v in buckets.items()}
report={'branch':sys.argv[1],'candidate_partition':certs,'open_count':len(original),
        'root_tree_sha256':hashlib.sha256(Path('root.tsv').read_bytes()).hexdigest(),
        'open_sha256':hashlib.sha256(Path('root.open').read_bytes()).hexdigest(),
        'status':'untrusted discovery; late/residual rows require checked bounds or nonhalting certificates'}
Path('report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
PY
