#!/usr/bin/env bash
set -euo pipefail
REPO="${GITHUB_WORKSPACE:-$PWD}"
ROOT="$REPO/im-results/agent20-raw132"
WORK="${RUNNER_TEMP:-/tmp}/raw132-branch"
mkdir -p "$WORK"
cd "$WORK"
test "${1:-}" = Raw132RFLC.lean
table=1RB---1RC---0RD---0RE---0RF---1LC---
tag=F0-1LC
prefix=Raw132RFLC
echo "21ba040da6d75dcf9742e63df636423bb07678cf40b0557b03b5efc2c6d992cf  $ROOT/raw132-packed-tools.tar.gz" | sha256sum -c -
tar -xzf "$ROOT/raw132-packed-tools.tar.gz"
depsdir="$(find /tmp/raw132-deps -name BB6Coverage.olean -printf '%h\n' | head -n 1)"
packdir="$(find /tmp/raw132-raw30 -name PackedCut.olean -printf '%h\n' | head -n 1)"
scanner="$(find /tmp/raw132-raw133 -name discover -type f -print -quit)"
test -n "$depsdir"; test -n "$packdir"; test -n "$scanner"
cp "$scanner" ./discover; chmod +x ./discover
ln -sfn "$depsdir" deps; ln -sfn "$packdir" packed
cp "$REPO/im-results/agent32-raw42/run42.py" .
g++ -O3 -std=c++17 "$REPO/im-results/agent1-ngram/ngram.cpp" -o ngram
python - <<'PY'
from pathlib import Path
s=Path('emit_packed132.py').read_text()
a='assert next(rows,None) is None and root.slot==11'
b="q,w,r=ord(a.move[2])-65,int(a.move[0]),int(a.move[1]=='R');node=root.kids[12*w+6*r+q]"
assert s.count(a)==s.count(b)==1
s=s.replace(a,'assert next(rows,None) is None').replace(b,"if a.move=='ALL': node=root\n    else:\n        "+b)
Path('emit_packed_general.py').write_text(s)
PY
./discover "$table" 6 10000 6 - - "$tag"
awk '{print NR-1,$1}' "$tag.open" > "$tag-input.txt"
./ngram 10 < "$tag-input.txt" > "$tag.ngram" 2> "$tag.remaining"
python run42.py < "$tag.remaining" > "$tag.run" 2> "$tag.final"
test ! -s "$tag.final"
test "$(( $(wc -l < "$tag.ngram") + $(wc -l < "$tag.run") ))" = 2782
cat <<'DIGESTS' | sha256sum -c -
8dd8e00a1f2dcaff931a8c218ac1e1ec1b57585584e516a68a24cfaa6943381c  F0-1LC.tsv
0af3e8b4ff5ebe664a5eee8c920d99de717bce58b41ae8863a997366ae9383e8  F0-1LC.ngram
ca1f3baa05affa6558531e3752f11380a846bab01be3a86aeb351afa6f5adc7d  F0-1LC.run
DIGESTS
export LEAN="$(command -v lean)"
python emit_packed_general.py --tsv "$tag.tsv" --tables "$tag-input.txt" --ngram "$tag.ngram" --run "$tag.run" --move ALL --out proof --prefix "$prefix" --bound 3000 --chunk 1200
python build132.py proof 4 | tee build.log
export LEAN_PATH="$WORK/proof:$depsdir:$packdir"
(cd "$ROOT"; lean -o "$WORK/$prefix.olean" "$prefix.lean") 2>&1 | tee root.log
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
(cd proof; sha256sum $(sed 's/$/.lean/' order.txt)) > sources.sha256
