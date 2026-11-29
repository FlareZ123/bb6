#!/usr/bin/env bash
# Rebuild the exact Raw132 E0=1LD/E1=1LC child using the existing packed checker.
set -euo pipefail
REPO="$(cd "${GITHUB_WORKSPACE:-$PWD}" && pwd)"
ROOT="$REPO/im-results/agent20-raw132"
WORK="${RUNNER_TEMP:-/tmp}/raw132-branch"
mkdir -p "$WORK"
cd "$WORK"
trap 'rm -f "$WORK/deps" "$WORK/packed"' EXIT
table=1RB---1RC---0RD---0RE---1LD1LC------
tag=LDLC
prefix=Raw132LDLC
echo "21ba040da6d75dcf9742e63df636423bb07678cf40b0557b03b5efc2c6d992cf  $ROOT/raw132-packed-tools.tar.gz" | sha256sum -c -
tar -xzf "$ROOT/raw132-packed-tools.tar.gz"
depsdir="$(find /tmp/raw132-deps -name BB6Coverage.olean -printf '%h\n' | head -n 1)"
packdir="$(find /tmp/raw132-raw30 -name PackedCut.olean -printf '%h\n' | head -n 1)"
scanner="$(find /tmp/raw132-raw133 -name discover -type f -print -quit)"
test -n "$depsdir"
test -n "$packdir"
test -n "$scanner"
cp "$scanner" ./discover
chmod +x ./discover
ln -sfn "$depsdir" deps
ln -sfn "$packdir" packed
cp "$REPO/im-results/agent32-raw42/run42.py" .
g++ -O3 -std=c++17 "$REPO/im-results/agent1-ngram/ngram.cpp" -o ngram
# In cut=5 all 24 moves are still enumerated (the sixth label may be introduced);
# every emitted node carries its own actual cut. Preserve that cut in both the
# checked tree and the root soundness invocation.
python3 - <<'PY'
from pathlib import Path
s=Path('emit_packed132.py').read_text()
pairs=[
 ("assert node.cut==6, 'this emitter currently expects all six labels introduced'",
  "assert node.cut in (5,6), 'this emitter expects cut 5 or 6'"),
 ('assert next(rows,None) is None and root.slot==11','assert next(rows,None) is None'),
 ("q,w,r=ord(a.move[2])-65,int(a.move[0]),int(a.move[1]=='R');node=root.kids[12*w+6*r+q]",
  "if a.move=='ALL': node=root\n    else:\n        q,w,r=ord(a.move[2])-65,int(a.move[0]),int(a.move[1]=='R');node=root.kids[12*w+6*r+q]"),
 ('checkAt {B} {cs} 6 {t}', 'checkAt {B} {cs} {n.cut} {t}'),
 ('TNFSupport parent 6', 'TNFSupport parent {n.cut}'),
 ('check {B} parent 6 {root}.tree', 'check {B} parent {n.cut} {root}.tree'),
 ('closedCut 6 {root}.tree', 'closedCut {n.cut} {root}.tree'),
 ('checkAt_sound {B} codes 6 0', 'checkAt_sound {B} codes {n.cut} 0'),
 ('cover_of_checked {B} parent 6 {root}.tree', 'cover_of_checked {B} parent {n.cut} {root}.tree')
]
for a,b in pairs:
    assert s.count(a)==1, (a,s.count(a))
    s=s.replace(a,b)
compile(s,'emit_packed_cut5.py','exec')
Path('emit_packed_cut5.py').write_text(s)
PY
./discover "$table" 5 10000 6 - - "$tag"
awk '{print NR-1,$1}' "$tag.open" > "$tag-input.txt"
./ngram 10 < "$tag-input.txt" > "$tag.ngram" 2> "$tag.remaining"
python3 run42.py < "$tag.remaining" > "$tag.run" 2> "$tag.final"
test ! -s "$tag.final"
test "$(wc -l < "$tag.open")" = 1561
test "$(wc -l < "$tag.ngram")" = 1529
test "$(wc -l < "$tag.run")" = 32
cat <<'DIGESTS' | sha256sum -c -
cbbd083fb66159b37c5ea98ceeb847b4e40dfec5d30aa8a1d42cb7cdd6605e4d  LDLC.tsv
aecff652760700d474927e6e8285f4c74f0b48ae961057d4451f2b3c68178ac5  LDLC-input.txt
d57a894d15364250ea13fc11fd90ef8aae38f1bfab3cb698c930da8ee8dc14dc  LDLC.ngram
2f6590ae550abb1e227f513df1c34b9c3c94bd37c0a40e971abb8310352a6daa  LDLC.run
DIGESTS
export LEAN="$(command -v lean)"
python3 emit_packed_cut5.py --tsv "$tag.tsv" --tables "$tag-input.txt" --ngram "$tag.ngram" --run "$tag.run" --move ALL --out proof --prefix "$prefix" --bound 100000 --chunk 1200
cp "$REPO/im-results/agent2-raw132/$prefix.lean" "$WORK/$prefix.lean"
# build132.py invokes the source-closure helper with PROOF_ROOT; keep the
# root inside its isolated workdir (the dispatcher initially supplies the repo path).
export PROOF_ROOT="$WORK/$prefix.lean"
test -s "$PROOF_ROOT"
python3 build132.py proof 4 | tee build.log
export LEAN_PATH="$WORK/proof:$depsdir:$packdir"
lean -o "$WORK/$prefix.olean" "$WORK/$prefix.lean" 2>&1 | tee root.log
python3 - <<'PY'
import re
from pathlib import Path
name='BB6.Agent20Raw132LDLC.exact_cover'
log=Path('root.log').read_text()
m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
assert m, log
assert set(x.strip() for x in m.group(1).split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'}
assert 'sorryAx' not in log
print('PASS',name,m.group(1))
PY
(cd proof; sha256sum $(sed 's/$/.lean/' order.txt)) > sources.sha256
