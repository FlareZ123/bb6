#!/usr/bin/env bash
set -euo pipefail
REPO="${GITHUB_WORKSPACE:-$PWD}"
ROOT="$REPO/im-results/agent47-raw132-rfld"
COMMON="$REPO/im-results/agent47-raw132-rfla"
TOOLS="$REPO/im-results/agent20-raw132/raw132-packed-tools.tar.gz"
WORK="${RUNNER_TEMP:-/tmp}/raw132-branch"
mkdir -p "$WORK"
cd "$WORK"
trap 'rm -f deps packed' EXIT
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
cp "$COMMON"/{emit_bitset.py,group_trees.py,build_rfla.py} .
cp "$ROOT/emit_rfld.py" .
mkdir -p hardproof
cp "$COMMON/BitsetBiDFA.lean" hardproof/
./discover 1RB---1RC---0RD---0RE---0RF---1LD--- 6 10000 6 - - F0-1LD
awk '{print NR-1,$1}' F0-1LD.open > F0-1LD-input.txt
./ngram 10 < F0-1LD-input.txt > F0-1LD.ngram 2> F0-1LD.remaining
python run42.py < F0-1LD.remaining > F0-1LD.run 2> F0-1LD.final
python "$ROOT/patch_discovery.py" "$ROOT"
export LEAN="$(command -v lean)"
export LEAN_PATH="$WORK/hardproof:$depsdir:$packdir"
(cd hardproof; "$LEAN" -j1 -o BitsetBiDFA.olean BitsetBiDFA.lean) | tee bitset-check.log
python emit_rfld.py --move ALL --out proof --chunk 2000
python group_trees.py proof 90000
(cd proof; sha256sum $(sed 's/$/.lean/' order.txt)) > sources.sha256
jobs=2
if [[ $(awk '/MemTotal/{print $2}' /proc/meminfo) -ge 12000000 ]]; then jobs=3; fi
python build_rfla.py proof "$jobs" | tee build.log
export LEAN_PATH="$WORK/proof:$WORK/hardproof:$depsdir:$packdir"
"$LEAN" -j1 -o "$WORK/Raw132RFLD.olean" "$ROOT/Raw132RFLD.lean" 2>&1 | tee root.log
python - <<'PY'
import re
name='BB6.Agent20Raw132RFLD.exact_cover'
log=open('root.log').read()
m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
assert m, (name,log)
assert set(x.strip() for x in m.group(1).split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
assert 'sorryAx' not in log
print('PASS',name,m.group(1))
PY
