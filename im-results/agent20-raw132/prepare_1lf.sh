#!/usr/bin/env bash
set -euo pipefail

REPO="$(cd "\${GITHUB_WORKSPACE:-$PWD}" && pwd)"
ROOT="$REPO/im-results/agent20-raw132"
WORK="\${RUNNER_TEMP:-/tmp}/raw132-rfle-1lf"
TOOLS="$WORK/tools"
RAW13_ARTIFACT=/tmp/raw132-deps
RAW133_ARTIFACT=/tmp/raw132-raw133
RAW30_ARTIFACT=/tmp/raw132-raw30

mkdir -p "$WORK" "$TOOLS" "$ROOT/proof1LF"
echo "== immutable inputs =="
echo "raw13 run=46037817669 artifact=raw13-closure-certified"
echo "raw133 run=46228796517 artifact=multiparent-raw133-cut-certified"
echo "raw30 run=46227430444 artifact=raw30-packed-OneRD"
echo "raw132 tools:"
echo "21ba040da6d75dcf9742e63df636423bb07678cf40b0557b03b5efc2c6d992cf  $ROOT/raw132-packed-tools.tar.gz" | sha256sum -c -
tar -xzf "$ROOT/raw132-packed-tools.tar.gz" -C "$TOOLS"

HARD_SCRIPT="$(find "$TOOLS" -type f -name hard132.py -print -quit)"
test -n "$HARD_SCRIPT"
TOOL_DIR="$(dirname "$HARD_SCRIPT")"
for f in emit_packed132.py build132.py; do
  test -s "$TOOL_DIR/$f"
done

test -d "$RAW13_ARTIFACT"
test -d "$RAW133_ARTIFACT"
test -d "$RAW30_ARTIFACT"

DEPS_DIR="$(find "$RAW13_ARTIFACT" -type f -name 'Agent46CanonicalCut.olean' -printf '%h\n' | head -n 1)"
if [[ -z "$DEPS_DIR" ]]; then
  DEPS_DIR="$(find "$RAW13_ARTIFACT" -type f -name 'Raw131Adapter.olean' -printf '%h\n' | head -n 1)"
fi
if [[ -z "$DEPS_DIR" ]]; then
  DEPS_DIR="$(find "$RAW13_ARTIFACT" -type f -name 'BB6Coverage.olean' -printf '%h\n' | head -n 1)"
fi
RAW133_DIR="$(find "$RAW133_ARTIFACT" -type f -name 'Raw133Base.olean' -printf '%h\n' | head -n 1)"
PACKED_DIR="$(find "$RAW30_ARTIFACT" -type f -name 'FastCut.olean' -printf '%h\n' | head -n 1)"
if [[ -z "$PACKED_DIR" ]]; then
  PACKED_DIR="$(find "$RAW30_ARTIFACT" -type f -name 'PackedCut.olean' -printf '%h\n' | head -n 1)"
fi
test -n "$DEPS_DIR"
test -n "$RAW133_DIR"
test -n "$PACKED_DIR"
echo "deps=$DEPS_DIR"
echo "raw133=$RAW133_DIR"
echo "packed=$PACKED_DIR"

DISCOVER="$(find "$RAW133_ARTIFACT" -type f -name discover -print -quit)"
if [[ -n "$DISCOVER" ]]; then
  cp "$DISCOVER" "$TOOL_DIR/discover"
  chmod +x "$TOOL_DIR/discover"
else
  echo "Raw133 artifact did not contain discover; compiling the committed original scanner."
  g++ -std=c++17 -O3 -I "$REPO/im-results/agent32-linear-side-cycle" \
    "$REPO/im-results/agent1-multiparent-cut/discover.cpp" -o "$TOOL_DIR/discover"
fi
cp "$REPO/im-results/agent32-raw42/run42.py" "$TOOL_DIR/run42.py"
g++ -std=c++17 -O3 "$REPO/im-results/agent1-ngram/ngram.cpp" -o "$TOOL_DIR/ngram"

export LEAN="$(command -v lean)"
export LEAN_PATH="$WORK:$TOOL_DIR:$TOOL_DIR/deps:$TOOL_DIR/packed:$RAW133_DIR:$DEPS_DIR:$PACKED_DIR:$ROOT:$ROOT/proof1LF:$REPO/im-results/agent13-coverage:$REPO/im-results/agent1-multiparent-cut"
ln -sfn "$DEPS_DIR" "$TOOL_DIR/deps"
ln -sfn "$PACKED_DIR" "$TOOL_DIR/packed"

cd "$ROOT"
echo "== compile exact Raw132 source interfaces =="
lean -o "$WORK/Raw132Base.olean" Raw132Base.lean
lean -o "$WORK/Raw132FirstCut.olean" Raw132FirstCut.lean
lean -o "$WORK/Raw132RF.olean" Raw132RF.lean

cd "$TOOL_DIR"
echo "== reconstruct the authentic 0RF/1LE search frontier =="
table=1RB---1RC---0RD---0RE---0RF---1LE---
tag=0RF-1LE
./discover "$table" 6 10000 6 - - "$tag-full"
test -s "$tag-full.open"
awk '{print NR-1,$1}' "$tag-full.open" > "$tag-input.txt"
./ngram 10 < "$tag-input.txt" > "$tag.ngram" 2> "$tag.remaining"
python3 run42.py < "$tag.remaining" > "$tag.run" 2> "$tag.final"
./ngram 12 < "$tag.final" > "$tag.ngram12" 2> "$tag.final2"

cat > "$tag.expected-final" <<'EOF'
1846 1RB0LA1RC1RB0RD0RB0RE---0RF1LA1LE1LF
2217 1RB0LE1RC0LA0RD---0RE1RA0RF0LB1LE1LF
EOF
diff -u "$tag.expected-final" "$tag.final"
test ! -s "$tag.ngram12"
diff -u "$tag.final" "$tag.final2"

python3 - "$tag" <<'PY'
from collections import Counter
from pathlib import Path
import sys
tag = sys.argv[1]
tables = Path(tag + "-full.open").read_text().splitlines()
by_id = dict(enumerate(tables))
def move(table):
    return table[33:36]
def rows(path):
    return [line.split() for line in Path(path).read_text().splitlines()]
ngram = rows(tag + ".ngram")
run = rows(tag + ".run")
final = rows(tag + ".final")
assert len(tables) == 4498, len(tables)
assert len(ngram) == 4310, len(ngram)
assert len(run) == 186, len(run)
assert len(final) == 2, len(final)
ngram_counts = Counter(move(by_id[int(row[0])]) for row in ngram)
run_counts = Counter(move(by_id[int(row[0])]) for row in run)
assert ngram_counts == {
    "0LF": 598, "1LA": 344, "1LB": 294, "1LC": 120,
    "1LD": 37, "1LF": 1937, "1RF": 980,
}, ngram_counts
assert run_counts == {
    "0LF": 13, "1LA": 23, "1LB": 12, "1LC": 5,
    "1LF": 121, "1RF": 12,
}, run_counts
assert [int(row[0]) for row in final] == [1846, 2217]
assert all(move(by_id[int(row[0])]) == "1LF" for row in final)
print("PASS: exact 4,498-leaf census; F1=1LF has 1,937 NGram + 121 run + 2 block-8 leaves")
PY

printf '1846 block 1 8 2 1 0 2150\n2217 block 2 8 1 2 0 9265\n' >> "$tag.run"
cat <<'DIGESTS' | sha256sum -c -
31c52de41a8dc475a6d7856e260e48f5a8555a567ccf96d308b0688ae393522  0RF-1LE-full.tsv
ef72538a6a70a5635f8e085a204f1a44659873b87ae4286457159cfeafd8b88d  0RF-1LE.ngram
1f936d9d4980a42dde1157ed0770ef306a6112033ae412f0207536b97a11f891  0RF-1LE.run
DIGESTS
python3 hard132.py
cat <<'HARD' | sha256sum -c -
cf0ca4f1f3304a5f85dc622120ce3adefe0e2024dcbf27c165a2e80d6a983ab0  Raw132Hard1846.lean
16a4a1de764aa69f9dcf9f95513535d611e1da0058411f1c9dfbb538332ac717  Raw132Hard2217.lean
HARD
LEAN_PATH=packed:deps "$LEAN" -o Raw132Hard1846.olean Raw132Hard1846.lean
LEAN_PATH=packed:deps "$LEAN" -o Raw132Hard2217.olean Raw132Hard2217.lean

echo "== emit and compile the F1=1LF five-hole Cover =="
python3 emit_packed132.py --move 1LF --out proof1LF --prefix Raw132RFLELF --chunk 1200
export LEAN_PATH="$TOOL_DIR/proof1LF:$LEAN_PATH"
python3 build132.py proof1LF 3
cp -a proof1LF/. "$ROOT/proof1LF/"
ROOT_SOURCE="$(find "$ROOT/proof1LF" "$TOOL_DIR" -type f -name Raw132RFLELFRoot.lean -print -quit)"
test -n "$ROOT_SOURCE"
if [[ "$ROOT_SOURCE" != "$ROOT/proof1LF/Raw132RFLELFRoot.lean" ]]; then
  cp "$ROOT_SOURCE" "$ROOT/proof1LF/Raw132RFLELFRoot.lean"
fi

export LEAN_PATH="$ROOT/proof1LF:$WORK:$TOOL_DIR:$TOOL_DIR/deps:$TOOL_DIR/packed:$RAW133_DIR:$DEPS_DIR:$PACKED_DIR:$ROOT:$REPO/im-results/agent13-coverage:$REPO/im-results/agent1-multiparent-cut"
echo "== axiom-audit exact child theorem =="
lean -o "$WORK/Raw132RFLELF.olean" "$ROOT/Raw132RFLELF.lean" 2>&1 | tee "$WORK/Raw132RFLELF.axioms.log"
python3 - "$WORK/Raw132RFLELF.axioms.log" <<'PY'
import re, sys
log = open(sys.argv[1]).read()
name = "BB6.Agent20Raw132RFLELF.cover"
m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
if not m:
    raise SystemExit(f"missing axiom report for {name}")
axioms = {x.strip() for x in m.group(1).split(",") if x.strip()}
bad = axioms - {"propext", "Classical.choice", "Quot.sound"}
if bad:
    raise SystemExit(f"{name} uses unapproved axioms: {sorted(bad)}")
if "sorryAx" in log or "native_decide" in log:
    raise SystemExit("unapproved trust dependency in source-check log")
if "Cover (WeightedBound 3000)" not in log:
    raise SystemExit("missing the exact weighted-bound-3000 Cover type")
print(f"PASS: {name}, axioms={sorted(axioms)}")
PY

find "$ROOT/proof1LF" -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum > "$WORK/proof1LF-sources.sha256"
echo "== generated Lean source inventory =="
cat "$WORK/proof1LF-sources.sha256"
