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
case "$kind" in
 E1RBC100) code=0; B=11145;;
 E1RBC102) code=2; B=11977;;
 E1RBC110) code=10; B=942640;;
 E1RBC115) code=15; B=4423;;
 E1RBC120) code=20; B=803;;
 E1RBC121) code=21; B=1199;;
 E1RBC122) code=22; B=0;;
 E1RBC123) code=23; B=1370;;
 E1RBC104) code=4; B=799;;
 E1RBC105) code=5; B=0;;
 E1RBC109) code=9; B=0;;
 E1RBC106) code=6; B=367;;
 E1RBC113) code=13; B=2290;;
 E1RBC117) code=17; B=12086;;
 E1RBC118) code=18; B=2876;;
 E1RBC119) code=19; B=1023;;
 E1RBC108) code=8; B=392;;
 *) exit 2;;
esac
printf -v cc '%02d' "$code"
src="$PWD/im-results/agent3-raw139-e1-oneRB"
g++ -std=c++17 -O3 im-results/agent48-raw139-e0-0re/replay.cpp -o "$work/replay"
"$work/replay" 140 2 7 24 11 24 14 "$code" 24 16 24 7 24 24 > "$work/partition.json"
node "$src/discover-grafts.cjs" "$work/partition.json" "$work/bank.json" "$code"
export PYTHONPATH="$PWD/im-results/agent48-raw139-f1-oneRA"
python3 "$src/emit-grafts.py" "$work/partition.json" "$work/bank.json" "$work/imports" "$code" 600 "$B"
B=$(cat "$work/actual-bound.txt")
cp "$base"/UnaryGrow{,Bridge,Reflect}.lean "$work/imports/"
cp "$src"/ExcursionCounter{Core,Source}.lean "$src"/C1Code{5Nested,9Sweep}.lean "$work/imports/"
if [[ "$code" == 22 ]]; then
  node "$src/emit-moving-pump.js" "$src/code22-moving-pump-certificate.json" "$work/imports"
fi
root="A3E1OneRBC1Code${cc}Cover"
ns="BB6.Agent3Raw139E1OneRBC1Code${cc}"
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
 --theorem "$ns.weighted" --parent-table "[7,24,11,24,14,$code,24,16,24,7,24,24]" \
 --weighted-bound "$B" --artifact-name "raw139-$kind-certified" \
 --provenance-input "$src/discover-grafts.cjs" --provenance-input "$src/emit-grafts.py" | tee "$work/log"
python3 - "$work/log" "$ns" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
for t in ["hRoot","weighted","all_completions_weighted"]:
 name=sys.argv[2]+"."+t
 m=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",s,re.S)
 if m: used={x.strip() for x in m.group(1).split(",") if x.strip()}
 elif "'"+name+"' does not depend on any axioms" in s: used=set()
 else: raise SystemExit("Missing axiom audit: "+name)
 assert used<={"propext","Classical.choice","Quot.sound"},(name,used)
 print(name,sorted(used))
PY
