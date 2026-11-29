#!/usr/bin/env bash
set -euo pipefail
REPO="${GITHUB_WORKSPACE:-$PWD}"
ROOT="$REPO/im-results/agent47-raw132-rfla"
TOOLS="$REPO/im-results/agent20-raw132/raw132-packed-tools.tar.gz"
WORK="${RUNNER_TEMP:-/tmp}/raw132-branch"
mkdir -p "$WORK"
cd "$WORK"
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
cp "$ROOT"/{emit_bitset.py,emit_rfla.py,group_trees.py,build_rfla.py,extra-run.txt} .
mkdir -p hardproof
cp "$ROOT/BitsetBiDFA.lean" hardproof/
./discover 1RB---1RC---0RD---0RE---0RF---1LA--- 6 10000 6 - - F0-1LA
awk '{print NR-1,$1}' F0-1LA.open > F0-1LA-input.txt
./ngram 10 < F0-1LA-input.txt > F0-1LA.ngram 2> F0-1LA.remaining
python run42.py < F0-1LA.remaining > F0-1LA.run 2> F0-1LA.final
./ngram 11 < F0-1LA.final > F0-1LA.extra-ngram 2> F0-1LA.after-ngram
cat F0-1LA.ngram F0-1LA.extra-ngram > F0-1LA.all-ngram
cat F0-1LA.run extra-run.txt > F0-1LA.all-run
test "$(wc -l < F0-1LA-input.txt)" = 7598
test "$(wc -l < F0-1LA.after-ngram)" = 9
cat <<'DIGESTS' | sha256sum -c -
bbc9bc011ba0d1ba6a9250ca94453d0bd8ecad2ac269d59d20fe4cd263d4d70b  F0-1LA.tsv
7ce0727500b1662bc2678c348fd8e90b287b6dc0d32bf8597e462ef8b5ad0cf0  F0-1LA.ngram
b4f9d5ce4658af88d77c098e82f7b67b9ba220ada396aaf662df49705fd10b99  F0-1LA.run
ce1b825272e3e4a9254e860fbfe7303dd61b45d1377af404fed2952040e2b161  F0-1LA.all-ngram
7afedeade84f28caa08e290abf5fb457603e147e0ca5fad46e2c48e0f7c070ee  F0-1LA.all-run
DIGESTS
export LEAN="$(command -v lean)"
export LEAN_PATH="$WORK/hardproof:$depsdir:$packdir"
(cd hardproof; "$LEAN" -j1 -o BitsetBiDFA.olean BitsetBiDFA.lean) | tee bitset-check.log
python emit_rfla.py --move ALL --out proof --chunk 2000
python group_trees.py proof 90000
(cd proof; sha256sum $(sed 's/$/.lean/' order.txt)) > sources.sha256
jobs=2
if [[ $(awk '/MemTotal/{print $2}' /proc/meminfo) -ge 12000000 ]]; then jobs=3; fi
python build_rfla.py proof "$jobs" | tee build.log
export LEAN_PATH="$WORK/proof:$WORK/hardproof:$depsdir:$packdir"
"$LEAN" -j1 -o "$WORK/Raw132RFLA.olean" "$ROOT/Raw132RFLA.lean" 2>&1 | tee root.log
python - <<'PY'
import re
name='BB6.Agent20Raw132RFLA.exact_cover'
log=open('root.log').read()
m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
assert m, (name,log)
assert set(x.strip() for x in m.group(1).split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
assert 'sorryAx' not in log
print('PASS',name,m.group(1))
PY
rm deps packed
