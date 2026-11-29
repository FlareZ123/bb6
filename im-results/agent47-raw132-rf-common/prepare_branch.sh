#!/usr/bin/env bash
set -euo pipefail
REPO="${GITHUB_WORKSPACE:-$PWD}"
ROOT="$REPO/$1"
COMMON="$REPO/im-results/agent47-raw132-rf-common"
CHECKER="$REPO/im-results/agent47-raw132-rfla"
TOOLS="$REPO/im-results/agent20-raw132/raw132-packed-tools.tar.gz"
WORK="${RUNNER_TEMP:-/tmp}/raw132-branch"
mkdir -p "$WORK"
cd "$WORK"
trap 'rm -f deps packed' EXIT
mapfile -t cfg < <(python3 - "$ROOT/config.json" <<'PY'
import json,sys
c=json.load(open(sys.argv[1]))
for k in ['tag','prefix','table']: print(c[k])
PY
)
tag="${cfg[0]}"; prefix="${cfg[1]}"; table="${cfg[2]}"
echo "21ba040da6d75dcf9742e63df636423bb07678cf40b0557b03b5efc2c6d992cf  $TOOLS" | sha256sum -c -
tar -xzf "$TOOLS"
depsdir="$(find /tmp/raw132-deps -name BB6Coverage.olean -printf '%h\n' | head -n 1)"
packdir="$(find /tmp/raw132-raw30 -name PackedCut.olean -printf '%h\n' | head -n 1)"
scanner="$(find /tmp/raw132-raw133 -name discover -type f -print -quit)"
test -n "$depsdir"; test -n "$packdir"; test -n "$scanner"
cp "$scanner" ./discover; chmod +x ./discover
ln -sfn "$depsdir" deps; ln -sfn "$packdir" packed
cp "$REPO/im-results/agent32-raw42/run42.py" .
g++ -O3 -std=c++17 "$REPO/im-results/agent1-ngram/ngram.cpp" -o ngram
cp "$CHECKER"/{emit_bitset.py,group_trees.py,build_rfla.py} .
cp "$COMMON/emit_branch.py" .
mkdir -p hardproof
cp "$CHECKER/BitsetBiDFA.lean" hardproof/
./discover "$table" 6 10000 6 - - "$tag"
awk '{print NR-1,$1}' "$tag.open" > "$tag-input.txt"
./ngram 10 < "$tag-input.txt" > "$tag.ngram" 2> "$tag.remaining"
python run42.py < "$tag.remaining" > "$tag.run" 2> "$tag.final"
python "$COMMON/patch_discovery.py" "$ROOT"
export LEAN="$(command -v lean)"
export LEAN_PATH="$WORK/hardproof:$depsdir:$packdir"
(cd hardproof; "$LEAN" -j1 -o BitsetBiDFA.olean BitsetBiDFA.lean) | tee bitset-check.log
python emit_branch.py "$ROOT" --move ALL --out proof --chunk 1500
python group_trees.py proof 90000
(cd proof; sha256sum $(sed 's/$/.lean/' order.txt)) > sources.sha256
jobs=2
if [[ $(awk '/MemTotal/{print $2}' /proc/meminfo) -ge 12000000 ]]; then jobs=3; fi
python build_rfla.py proof "$jobs" | tee build.log
export LEAN_PATH="$WORK/proof:$WORK/hardproof:$depsdir:$packdir"
"$LEAN" -j1 -o "$WORK/$prefix.olean" "$ROOT/$prefix.lean" 2>&1 | tee root.log
python - "$prefix" <<'PY'
import re,sys
name=f'BB6.Agent20{sys.argv[1]}.exact_cover'
log=open('root.log').read()
m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
assert m, (name,log)
assert set(x.strip() for x in m.group(1).split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
assert 'sorryAx' not in log
print('PASS',name,m.group(1))
PY
