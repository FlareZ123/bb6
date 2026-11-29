#!/usr/bin/env bash
# Run from repository root. Each stage is independently reproducible.
set -euo pipefail
repo="$PWD"
d="$repo/im-results/agent1-multiparent-cut/raw19-0la-0rd"
w=/tmp/raw19-mixed
mkdir -p "$w"
cp "$d/"{MixedListCut.lean,search.cpp,recipes.tsv,sibling-counters.tsv,emit_list.py,build_mixed.py,compress.py} "$w/"
cd "$w"
for f in 15220979453 15298585428 15300326686; do
 gh api "repos/FlareZ123/bb6/actions/artifacts/$f/zip" > "$f.zip"
done
sha256sum -c <<'SUM'
834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2  15220979453.zip
10c723efc5db5cfba581811e58fe41880f4d545f5a248f9d0b968fef39dabd5d  15298585428.zip
b22e092751d1751c8f1ab41f387ca1e2c4b39f86764f9320f1839617451e82e7  15300326686.zip
SUM
unzip -oq 15220979453.zip -d bulkdeps
unzip -oq 15298585428.zip 'FastCut.*' 'PackedCut.*' 'PackedCycle.*' 'PackedZipper.*' -d packed
unzip -oq 15300326686.zip 'tmp/a46-raw13/*' -d original
export LEAN_PATH="$PWD/bulkdeps:$PWD/packed:$PWD/original/tmp/a46-raw13:$PWD"
lean -j1 -o MixedListCut.olean MixedListCut.lean >mixed.log
cat mixed.log
grep -F "'BB6.Agent1MixedListCut.cover' depends on axioms: [propext, Classical.choice, Quot.sound]" mixed.log
g++ -std=c++17 -O3 -I "$repo/im-results/agent32-linear-side-cycle" "$repo/im-results/agent1-multiparent-cut/discover.cpp" -o discover
g++ -std=c++17 -O3 search.cpp -o search
env -u BB6_LATE_STATE ./discover 1RB0RD1RC---0LC0LA------------------ 4 994 7 - - root
cp root.tsv tree.tsv
cp root.open 0RD.open
test "$(wc -l < 0RD.open)" -eq 10842
./search 0RD.open 0RD.cert 0RD.unknown 5000 0
./search 0RD.unknown 0RD.morecert 0RD.hard 100000 2
diff <(sort 0RD.hard) <(cut -d' ' -f1 recipes.tsv | sort)
./search 0RD.hard hard.cert hard.unknown 100000 0 recipes.tsv
test ! -s hard.unknown
cut -d' ' -f1 sibling-counters.tsv >siblings.open
./search siblings.open siblings.cert siblings.unknown 100000 0 sibling-counters.tsv
test ! -s siblings.unknown
for f in 0RD.cert 0RD.morecert hard.cert siblings.cert; do
 p=2; case "$f" in 0RD.*) p=9;; esac
 python3 compress.py "$f" "$f.min" "$p"
 mv "$f.min" "$f"
done
python3 emit_list.py proof 1500
lean -j1 -o proof/HardLeaves.olean proof/HardLeaves.lean >hard.log
cat hard.log
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' hard.log)" -eq 24
python3 build_mixed.py proof "$1" --jobs "$2" --shards 8
