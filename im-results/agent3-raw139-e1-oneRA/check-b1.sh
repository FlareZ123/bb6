#!/usr/bin/env bash
set -euo pipefail
kind="$1"
base="$PWD/im-results/agent3-raw139-e1-zeroRD"
work="$PWD/.tmp/a3-e1-$kind"
mkdir -p "$work/imports" "$work/reuse" "$work/build" /tmp/a3-e1-core
python3 im-results/agent13-coverage/unpack.py
gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/15175093456/zip" > /tmp/a3-e1-core.zip
unzip -q /tmp/a3-e1-core.zip -d /tmp/a3-e1-core
python3 im-results/agent3-raw139-e0-oneLB/merge-bank.py "$work/reuse" "$work/imports" /tmp/a3-e1-core
src="$PWD/im-results/agent3-raw139-e1-oneRA"
cp "$src/E1RAB1LongCycle.lean" "$work/imports/"
case "$kind" in
 E1RAB1Leaf) root=E1RAB1LongCycle; theorem=BB6.Agent3E1RAB1LongCycle.never; table='[7,17,11,4,14,21,6,16,9,3,24,1]'; B=0;;
 E1RAB1Code04)
  g++ -std=c++17 -O3 im-results/agent48-raw139-e0-0re/replay.cpp -o "$work/replay"
  "$work/replay" 140 2 7 24 11 4 14 24 24 16 24 3 24 24 > "$work/partition.json"
  export PYTHONPATH="$PWD/im-results/agent48-raw139-f1-oneRA"
  python3 "$src/emit-b1.py" "$work/partition.json" "$src/B1ZeroLB-candidate-bank.json" "$work/imports"
  cp "$base"/UnaryGrow{,Bridge,Reflect}.lean "$work/imports/"
  root=A3E1OneRAB1Code04Cover; theorem=BB6.Agent3Raw139E1OneRAB1Code04.weighted; table='[7,24,11,4,14,24,24,16,24,3,24,24]'; B=834;;
 *) exit 2;;
esac
python3 tools/lean_compile_closure.py "$work/imports/$root.lean" \
 --source-root "$work/imports" --workdir "$work/build" --jobs 3 \
 --override BlockFAR=im-results/agent13-block-far/BlockFAR.lean \
 --override RootShift=im-results/agent8-coverage-contract/RootShift.lean \
 --override SparseZipper=im-results/agent50-weighted-tnf-pilot/SparseZipper.lean \
 --override Symmetry=im-results/agent8-coverage-contract/Symmetry.lean \
 --override Frontier=im-results/agent8-coverage-contract/Frontier.lean \
 --override PackedPrefixAudit=im-results/agent48-prefix-audit/PackedPrefixAudit.lean \
 --precompiled-manifest "$work/reuse/manifest.json" --precompiled-dir "$work/reuse" \
 --manifest "$work/manifest.json" --label "$kind" \
 --theorem "$theorem" --parent-table "$table" \
 --weighted-bound "$B" --artifact-name "raw139-$kind-certified" \
 --provenance-input "$src/B1ZeroLB-candidate-bank.json" --provenance-input "$src/emit-b1.py" | tee "$work/log"
python3 - "$work/log" "$theorem" <<'PY'
import re,sys
s=open(sys.argv[1]).read(); name=sys.argv[2]
m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",s,re.S)
if m: used={x.strip() for x in m.group(1).split(",") if x.strip()}
elif "'"+name+"' does not depend on any axioms" in s: used=set()
else: raise SystemExit("Missing axiom audit: "+name)
assert used<={"propext","Classical.choice","Quot.sound"},(name,used)
print(name,sorted(used))
PY
