#!/usr/bin/env bash
set -euo pipefail
REPO="${GITHUB_WORKSPACE:-$PWD}"
ROOT="$REPO/im-results/agent47-raw132-rf0lf"
COMMON="$REPO/im-results/agent47-raw132-rfla"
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
trap 'rm -f deps packed' EXIT
cp "$REPO/im-results/agent32-raw42/run42.py" .
g++ -O3 -std=c++17 "$REPO/im-results/agent1-ngram/ngram.cpp" -o ngram
cp "$ROOT/emit_rf0lf.py" .
cp "$COMMON"/{group_trees.py,build_rfla.py} .
mkdir -p hardproof
./discover 1RB---1RC---0RD---0RE---0RF---0LF--- 6 10000 6 - - F0-0LF
awk '{print NR-1,$1}' F0-0LF.open > F0-0LF-input.txt
./ngram 10 < F0-0LF-input.txt > F0-0LF.ngram 2> F0-0LF.remaining
python run42.py < F0-0LF.remaining > F0-0LF.run 2> F0-0LF.final
test "$(wc -l < F0-0LF-input.txt)" = 3302
test ! -s F0-0LF.final
cat <<'DIGESTS' | sha256sum -c -
06a6da8c0b70c6b473f5faf95be1efc209fe62f94f3b746cccb5b6cbbed6c627  F0-0LF.tsv
2426771bfe28d03651e884a36242784a8d5a768a69fb1055977033948d85f5a2  F0-0LF.ngram
7e91ae255e15524aab3e5960ecd9576d10abe851be86eb8db35c80bb5335a645  F0-0LF.run
DIGESTS
export LEAN="$(command -v lean)"
python emit_rf0lf.py --move ALL --out proof --chunk 1500
python group_trees.py proof 90000
(cd proof; sha256sum $(sed 's/$/.lean/' order.txt)) > sources.sha256
jobs=2
if [[ $(awk '/MemTotal/{print $2}' /proc/meminfo) -ge 12000000 ]]; then jobs=3; fi
python build_rfla.py proof "$jobs" | tee build.log
export LEAN_PATH="$WORK/proof:$depsdir:$packdir"
"$LEAN" -j1 -o "$WORK/Raw132RF0LF.olean" "$ROOT/Raw132RF0LF.lean" 2>&1 | tee root.log
python - <<'PY'
import re
name='BB6.Agent20Raw132RF0LF.exact_cover'
log=open('root.log').read()
m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
assert m, (name,log)
assert set(x.strip() for x in m.group(1).split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
assert 'sorryAx' not in log
print('PASS',name,m.group(1))
PY
