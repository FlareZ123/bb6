#!/usr/bin/env bash
# Reconstruct preserved E2 recipes and check the whole source-connected branch.
set -euo pipefail
: "${B:?B1 code}"
: "${GH_TOKEN:?GitHub Actions token}"
ROOT="$(pwd)"
D="$ROOT/im-results/agent48-raw10-box11"
WORK=/tmp/box11-e2
mkdir -p "$WORK/deps" /tmp/box11-zips
for id in 15158192432 15250836225; do
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "/tmp/box11-zips/$id.zip"
done
printf '%s\n' \
 '783b0daa58f8d42e6bc49bb29b6cb743b70acc6070337faa2686aa02379c55e9  /tmp/box11-zips/15158192432.zip' \
 'bf8ed92ad5dc8a2ef10c0c86df6602c82afcf027d2cf149ff960239ef5b33706  /tmp/box11-zips/15250836225.zip' | sha256sum -c -
unzip -q /tmp/box11-zips/15158192432.zip -d "$WORK/deps"
unzip -p /tmp/box11-zips/15250836225.zip | tar xz -C "$WORK"
cp "$D"/{scan.py,Box11Core.lean,Box11BranchCore.lean,Box11Join.lean,e2-branch-tools.json.zlib.b64,e2-wide-tools.json.zlib.b64} "$WORK/"
tar xzf "$ROOT/im-results/agent48-generic-block/source.tar.gz" -C "$WORK"
cd "$WORK"
sed -i '/^import FastThreeHoleAudit$/d' GenericSparseBlock.lean
printf '%s\n' \
 'cdcf5908768f7a66a6020af67112ab6c4d4e6fbaa4ab5efc9df3929881473fff  GenericBlock.lean' \
 '1c9e4457e80d746d29649cbedbb648b7e37e5fcfc62e5b8c87fbe1029e529f61  GenericSparseBlock.lean' | sha256sum -c -
export LEAN_PATH="$WORK:$WORK/deps/tmp/a49-raw10-box6-probe:$WORK/deps/tmp/a49-box6-proof"
lean --version
python3 - <<'PY'
import base64,hashlib,json,pathlib,zlib
for f,h in [('e2-branch-tools.json.zlib.b64','669a55ee566958d485772d946a7fd39500570055ba133387799ff66edd6f6cf5'),('e2-wide-tools.json.zlib.b64','ec7eddd07ffb25b7ec707ec8d2e843f397c1083fbc1f7db7b1040057b3383e77')]:
    raw=zlib.decompress(base64.b64decode(pathlib.Path(f).read_text()))
    assert hashlib.sha256(raw).hexdigest()==h
    for name,source in json.loads(raw).items():pathlib.Path(name).write_text(source)
PY
for m in Box11Core Box11BranchCore Box11Join GenericBlock GenericSparseBlock; do
  lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
done
python3 scan.py 2 200 "$B"
python3 solve_e2.py "$B"
python3 - "$B" <<'PY'
import json,sys
b=int(sys.argv[1]); n={1:14,3:110,8:73,12:108,13:4}[b]
if b==13:
    assert len(json.load(open(f'e2b{b}-solve.json'))['left'])==n
    sys.exit(0)
assert len(json.load(open(f'e2b{b}-solve.json'))['left'])==len(json.load(open(f'e2b{b}-wide.json')))==n
PY
if [[ "$B" == 13 ]]; then
  python3 e2_blockcert.py
else
  python3 e2-wide.py "$B"
fi
python3 emit_e2.py "$B"
# Group small hard certificates and joins; preserve all original kernel checks.
python3 pack-e2.py "$B" Hard 4
python3 pack-e2.py "$B" Join 8
P="E2B$B"
N=$(find . -maxdepth 1 -name "${P}HardPack*.lean" | wc -l)
S=$(find . -maxdepth 1 -name "${P}Shard*.lean" | wc -l)
J=$(find . -maxdepth 1 -name "${P}JoinPack*.lean" | wc -l)
python3 compile_e2.py "$P" HardPack 0 "$N" 2
lean -j1 -o "${P}External.olean" "${P}External.lean"
python3 compile_e2.py "$P" Shard 0 "$S" 2
python3 compile_e2.py "$P" JoinPack 0 "$J" 1
lean -j1 -o "${P}Cover.olean" "${P}Cover.lean" | tee "${P}Cover.log"
grep -F "source_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]" "${P}Cover.log"
# Ship the checked source/object closure except separately pinned dependency ZIPs.
mkdir -p /tmp/box11-e2-output
tar czf "/tmp/box11-e2-output/${P}.tar.gz" "${P}"*.lean "${P}"*.olean "${P}Cover.log" Box11Core.{lean,olean} Box11BranchCore.{lean,olean} Box11Join.{lean,olean} GenericBlock.{lean,olean} GenericSparseBlock.{lean,olean}
cp "${P}Cover.log" /tmp/box11-e2-output/
