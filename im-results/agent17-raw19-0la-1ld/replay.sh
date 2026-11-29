#!/usr/bin/env bash
set -euo pipefail
repo="$PWD"
d="$repo/im-results/agent17-raw19-0la-1ld"
shared="$repo/im-results/agent1-multiparent-cut/raw19-0la-0rd"
w="${BB6_REPLAY_WORK:-/tmp/raw19-mixed}"
mkdir -p "$w"
cp "$shared/"{MixedListCut.lean,search.cpp,compress.py,build_mixed.py} "$w/"
cp "$d/"{emit.py,late.tsv} "$w/"
gzip -dc "$d/recipes.tsv.gz" > "$w/recipes.tsv"
echo "2cc897094d8c85b2f7b89f1165dfbb1a9dbc53fb0c475f21a82446d5675901fd  $w/recipes.tsv" | sha256sum -c -
cd "$w"
python - <<'PY'
from pathlib import Path
p=Path('search.cpp');s=p.read_text()
a="if(s[0]=='G')return Spec(stoi(s.substr(1)));"
assert s.count(a)==1
p.write_text(s.replace(a,a+"if(s[0]=='N')return Spec(stoi(a[0].substr(1)),stoi(a[1]),stoi(a[2]));"))
p=Path('build_mixed.py');s=p.read_text()
assert 'R19LaRdRoot' in s and 'BB6.Agent1Raw19LaRd.cover' in s
p.write_text(s.replace('R19LaRdRoot','R19LaLdRoot').replace('BB6.Agent1Raw19LaRd.cover','BB6.Agent17Raw19LaLd.cover'))
PY
gh api repos/FlareZ123/bb6/actions/artifacts/15220979453/zip > bulk.zip
gh api repos/FlareZ123/bb6/actions/artifacts/15298585428/zip > packed.zip
gh api repos/FlareZ123/bb6/actions/artifacts/15300326686/zip > original.zip
sha256sum -c <<'EOF'
834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2  bulk.zip
10c723efc5db5cfba581811e58fe41880f4d545f5a248f9d0b968fef39dabd5d  packed.zip
b22e092751d1751c8f1ab41f387ca1e2c4b39f86764f9320f1839617451e82e7  original.zip
EOF
mkdir -p bulkdeps packed original
unzip -oq bulk.zip -d bulkdeps
unzip -oq packed.zip 'FastCut.*' 'PackedCut.*' 'PackedCycle.*' 'PackedZipper.*' -d packed
unzip -oq original.zip -d original
export LEAN_PATH="$w/bulkdeps:$w/packed:$w/original/tmp/a46-raw13:$w:$w/proof"
lean -j1 -o MixedListCut.olean MixedListCut.lean >mixed.log
cat mixed.log
grep -F "'BB6.Agent1MixedListCut.cover' depends on axioms: [propext, Classical.choice, Quot.sound]" mixed.log
g++ -std=c++17 -O3 -I "$repo/im-results/agent32-linear-side-cycle" "$repo/im-results/agent1-multiparent-cut/discover.cpp" -o discover
g++ -std=c++17 -O3 search.cpp -o search
env -u BB6_LATE_STATE ./discover 1RB1LD1RC---0LC0LA------------------ 4 994 7 - - root
cp root.tsv tree.tsv
cp root.open open.tsv
test "$(wc -l < open.tsv)" = 56117
./search open.tsv base.cert base.unknown 5000 0
test "$(wc -l < base.unknown)" = 395
./search base.unknown more.cert more.unknown 100000 2
test "$(wc -l < more.unknown)" = 353
cut -d' ' -f1 recipes.tsv > hard.open
cat hard.open <(cut -d' ' -f1 late.tsv) | sort > classified
sort more.unknown | diff - classified
./search hard.open hard.cert hard.unknown 100000 2 recipes.tsv
test ! -s hard.unknown
python compress.py base.cert base.min 9
python compress.py more.cert more.min 9
python compress.py hard.cert hard.min 2
if [[ "$1" == banks ]]; then exit 0; fi
python emit.py proof 1500
if [[ "$1" == prepare ]]; then exit 0; fi
if [[ "$1" == assembly ]]; then
  : >hard.log
  for f in proof/LdHard*.lean; do
    lean -j1 -o "${f%.lean}.olean" "$f" >>hard.log
  done
  test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' hard.log)" -eq 353
fi
python build_mixed.py proof "$1" --jobs "$2" --shards 8
