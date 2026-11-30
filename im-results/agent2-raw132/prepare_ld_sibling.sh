#!/usr/bin/env bash
# Generate and kernel-check one complete E1 sibling, including exact hard residuals.
set -euo pipefail
REPO="$(cd "${GITHUB_WORKSPACE:-$PWD}" && pwd)"
ROOT="$REPO/im-results/agent2-raw132"
TOOLS="$REPO/im-results/agent20-raw132/raw132-packed-tools.tar.gz"
PACKHELP="$REPO/im-results/agent47-raw132-rfla"
branch="$1"
case "$branch" in
  0LE|1LA|1LB|1LE|1RE) cut=5 ;;
  0LF|0RF|1LF|1RF) cut=6 ;;
  *) echo "unknown E1 sibling $branch" >&2; exit 2 ;;
esac
tag="LD$branch"
prefix="Raw132$tag"
table="1RB---1RC---0RD---0RE---1LD${branch}------"
WORK="${RUNNER_TEMP:-/tmp}/raw132-branch"
mkdir -p "$WORK"
cd "$WORK"
trap 'rm -f "$WORK/deps" "$WORK/packed"' EXIT
echo "21ba040da6d75dcf9742e63df636423bb07678cf40b0557b03b5efc2c6d992cf  $TOOLS" | sha256sum -c -
tar -xzf "$TOOLS"
depsdir="$(find /tmp/raw132-deps -name BB6Coverage.olean -printf '%h\n' | head -n 1)"
packdir="$(find /tmp/raw132-raw30 -name PackedCut.olean -printf '%h\n' | head -n 1)"
scanner="$(find /tmp/raw132-raw133 -name discover -type f -print -quit)"
test -n "$depsdir"; test -n "$packdir"; test -n "$scanner"
cp "$scanner" ./discover; chmod +x ./discover
ln -sfn "$depsdir" deps; ln -sfn "$packdir" packed
cp "$REPO/im-results/agent32-raw42/run42.py" .
cp "$ROOT/emit_ld_sibling.py" .
cp "$PACKHELP"/{group_trees.py,build_rfla.py} .
g++ -O3 -std=c++17 "$REPO/im-results/agent1-ngram/ngram.cpp" -o ngram
./discover "$table" "$cut" 10000 6 - - "$tag"
awk '{print NR-1,$1}' "$tag.open" > "$tag-input.txt"
./ngram 10 < "$tag-input.txt" > "$tag.ngram" 2> "$tag.remaining"
python3 run42.py < "$tag.remaining" > "$tag.run" 2> "$tag.run-open"
./ngram 12 < "$tag.run-open" > "$tag.extra-ngram" 2> "$tag.final"
# The generator checks that the final unresolved ID and literal table list is
# exactly the frozen roster, then imports every hard Cover in a kernel-typed leaf.
python3 emit_ld_sibling.py "$branch" --roster "$ROOT/LD-residuals.tsv" --out proof --chunk 1500
python3 group_trees.py proof 90000
(cd proof; sha256sum $(sed 's/$/.lean/' order.txt)) > sources.sha256
sha256sum "$tag.tsv" "$tag-input.txt" "$tag.ngram" "$tag.run" "$tag.extra-ngram" "$tag.final" > discovery.sha256
mkdir -p hardproof
export LEAN="$(command -v lean)"
# Compile only the exact needed bank for this branch, against original sources.
# The packed checker continues to use the pinned accepted dependency artifacts.
if [[ "$branch" == 0RF ]]; then
  bank=Raw132RF805Cover
elif [[ -s "$tag.final" ]]; then
  bank=Raw132LDLiteralBank$branch
else
  bank=
fi
if [[ -n "$bank" ]]; then
  (cd "$REPO"; python tools/lean_compile_closure.py --workdir "$WORK/hardproof" --jobs 2 --manifest "$WORK/hardproof-manifest.json" "$ROOT/$bank.lean") 2>&1 | tee "$WORK/hardproof.log"
fi
jobs=2
if [[ $(awk '/MemTotal/{print $2}' /proc/meminfo) -ge 12000000 ]]; then jobs=3; fi
python3 build_rfla.py proof "$jobs" | tee build.log
export LEAN_PATH="$WORK/proof:$depsdir:$packdir:$WORK/hardproof"
cp "$ROOT/$prefix.lean" "$WORK/$prefix.lean"
"$LEAN" -j1 -o "$WORK/$prefix.olean" "$WORK/$prefix.lean" 2>&1 | tee root.log
python3 - "$prefix" <<'PY'
import re,sys
name=f'BB6.Agent20{sys.argv[1]}.exact_cover'
log=open('root.log').read()
m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
assert m,(name,log)
assert set(x.strip() for x in m.group(1).split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
assert 'sorryAx' not in log
print('PASS',name,m.group(1))
PY
