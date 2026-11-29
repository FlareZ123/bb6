#!/usr/bin/env bash
set -euo pipefail

REPO="${GITHUB_WORKSPACE:-$PWD}"
ROOT="$REPO/im-results/agent20-raw132"
WORK="${RUNNER_TEMP:-/tmp}/raw132-rfle-1la"
TOOLS="$WORK/tools"
RAW13_ARTIFACT=/tmp/raw132-deps
RAW133_ARTIFACT=/tmp/raw132-raw133
RAW30_ARTIFACT=/tmp/raw132-raw30

mkdir -p "$WORK" "$TOOLS" "$ROOT/proof1LA"
echo "== immutable inputs =="
echo "raw13 run=46037817669 artifact=raw13-closure-certified sha256=834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2"
echo "raw133 run=46228796517 artifact=multiparent-raw133-cut-certified"
echo "raw30 run=46227430444 artifact=raw30-packed-OneRD"
echo "raw132 tools:"
echo "21ba040da6d75dcf9742e63df636423bb07678cf40b0557b03b5efc2c6d992cf  $ROOT/raw132-packed-tools.tar.gz" | sha256sum -c -
tar -xzf "$ROOT/raw132-packed-tools.tar.gz" -C "$TOOLS"
find "$TOOLS" -maxdepth 3 -type f | sort | sed -n '1,100p'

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
if [[ -z "$RAW133_DIR" ]]; then
  RAW133_DIR="$(find "$RAW133_ARTIFACT" -type f -name 'Raw133Base.lean' -printf '%h\n' | head -n 1)"
fi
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

# The Raw133 artifact carries the already-built original multiparent scanner.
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

# Reuse the exact accepted semantic and packed objects, without trusting discovery
# output as proof. The generated Lean modules are checked below by the kernel.
export LEAN="$(command -v lean)"
export LEAN_PATH="$WORK:$TOOL_DIR:$TOOL_DIR/deps:$TOOL_DIR/packed:$RAW133_DIR:$DEPS_DIR:$PACKED_DIR:$ROOT:$ROOT/proof1LA:$REPO/im-results/agent13-coverage:$REPO/im-results/agent1-multiparent-cut"
ln -sfn "$DEPS_DIR" "$TOOL_DIR/deps"
ln -sfn "$PACKED_DIR" "$TOOL_DIR/packed"

cd "$ROOT"
echo "== compile exact Raw132 source interfaces =="
lean -o "$WORK/Raw132Base.olean" Raw132Base.lean
lean -o "$WORK/Raw132FirstCut.olean" Raw132FirstCut.lean
lean -o "$WORK/Raw132RF.olean" Raw132RF.lean

cd "$TOOL_DIR"
echo "== reconstruct the authentic 0RF/1LE search frontier =="
./discover 1RB---1RC---0RD---0RE---0RF---1LE--- 6 10000 6 - - 0RF-1LE-full
test -s 0RF-1LE-full.open
awk '{print NR-1,$1}' 0RF-1LE-full.open > 0RF-1LE-input.txt
./ngram 10 < 0RF-1LE-input.txt > 0RF-1LE.ngram 2> 0RF-1LE.remaining
python3 run42.py < 0RF-1LE.remaining > 0RF-1LE.run 2> 0RF-1LE.final
printf '1846 block 1 8 2 1 0 2150\n2217 block 2 8 1 2 0 9265\n' >> 0RF-1LE.run
python3 hard132.py
echo "open=$(wc -l < 0RF-1LE-full.open) ngram=$(wc -l < 0RF-1LE.ngram) run=$(wc -l < 0RF-1LE.run)"
sha256sum 0RF-1LE-full.open 0RF-1LE.ngram 0RF-1LE.run

echo "== emit and compile the F1=1LA five-hole Cover =="
python3 emit_packed132.py --move 1LA --out proof1LA --prefix Raw132RFLELA --chunk 1200
export LEAN_PATH="$TOOL_DIR/proof1LA:$LEAN_PATH"
python3 build132.py proof1LA 3
mkdir -p "$ROOT/proof1LA"
cp -a proof1LA/. "$ROOT/proof1LA/"
ROOT_SOURCE="$(find "$ROOT/proof1LA" "$TOOL_DIR" -type f -name Raw132RFLELARoot.lean -print -quit)"
test -n "$ROOT_SOURCE"
if [[ "$ROOT_SOURCE" != "$ROOT/proof1LA/Raw132RFLELARoot.lean" ]]; then
  cp "$ROOT_SOURCE" "$ROOT/proof1LA/Raw132RFLELARoot.lean"
fi

export LEAN_PATH="$ROOT/proof1LA:$WORK:$TOOL_DIR:$TOOL_DIR/deps:$TOOL_DIR/packed:$RAW133_DIR:$DEPS_DIR:$PACKED_DIR:$ROOT:$REPO/im-results/agent13-coverage:$REPO/im-results/agent1-multiparent-cut"
echo "== axiom-audit exact child theorem =="
cd "$ROOT"
lean -o "$WORK/Raw132RFLELA.olean" Raw132RFLELA.lean 2>&1 | tee "$WORK/Raw132RFLELA.axioms.log"
python3 - "$WORK/Raw132RFLELA.axioms.log" <<'PY'
import re, sys
log = open(sys.argv[1]).read()
name = "BB6.Agent20Raw132RFLELA.cover"
m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
if not m:
    raise SystemExit(f"missing axiom report for {name}")
axioms = {x.strip() for x in m.group(1).split(",") if x.strip()}
bad = axioms - {"propext", "Classical.choice", "Quot.sound"}
if bad:
    raise SystemExit(f"{name} uses unapproved axioms: {sorted(bad)}")
if "sorryAx" in log or "native_decide" in log:
    raise SystemExit("unapproved trust dependency in source-check log")
if "BB6.Agent20Raw132RFLELA.cover (m : BB6Coverage.Machine)" not in log:
    raise SystemExit("missing the exact child Cover theorem declaration")
if "WeightedBound 3000 m" not in log:
    raise SystemExit("child theorem does not expose the expected bound after Cover unfolds")
print(f"PASS: {name}, axioms={sorted(axioms)}")
PY

find "$ROOT/proof1LA" -type f -name '*.lean' -print0 | sort -z | xargs -0 sha256sum > "$WORK/proof1LA-sources.sha256"
echo "== generated Lean source inventory =="
cat "$WORK/proof1LA-sources.sha256"
# Do not let the uploaded continuation artifact duplicate the 260MB pinned
# dependency bundles through symlink traversal.
rm -f "$TOOL_DIR/deps" "$TOOL_DIR/packed"
