#!/usr/bin/env bash
# Usage: run from a temporary work directory; arguments are repository root
# and the 19 accepted zeroLA artifact ZIPs listed in the adjacent README.
set -euo pipefail
root=$(realpath "$1"); shift
D="$root/im-results/agent43-raw54-zeroLA"
S="$root/im-results/agent43-raw54-oneRF"
cp "$D"/{scan.cpp,far_scan.cpp,far_mut.cpp,long_scan.cpp,far_lib.hpp,periodic.py,extra_periodic.py} .
cp "$root/im-results/agent4-two-sided-automata/quotient.py" .
python3 "$S/harvest_bank.py" "$D/bank.txt" "$@"
echo 'a1a667b935be3dcf5448c6d9953ab8317a2684a379bb9f6d49aec4dd6dc44c22  bank.txt' | sha256sum -c -
python3 - <<'PY'
from pathlib import Path
p=Path('scan.cpp')
s=p.read_text()
assert 'T p={19,-1,20,-1,9,-1,15,4,-1,0,-1,-1};' in s
s=s.replace('T p={19,-1,20,-1,9,-1,15,4,-1,0,-1,-1};','T p={19,-1,20,-1,9,-1,15,4,-1,23,-1,-1};').replace('visit(p,5,6,depth)','visit(p,6,6,depth)')
p.write_text(s)
PY
for x in scan far_scan far_mut long_scan; do g++ -std=c++17 -O3 "$x.cpp" -o "$x"; done
./scan 500 6 1RF | tee 1RF.stats
echo 'a4026532542925b74376ecbdd2bbd8fb69154e74b4a3a8a817ad3c0779c8c215  1RF.tsv' | sha256sum -c -
./far_scan 1RF.open 1RF-bank | tee 1RF-bank.stats
./long_scan 1RF-bank.open 20000 > 1RF-long.tsv
python3 - <<'PY'
from pathlib import Path
known=set()
for l in open('1RF-long.tsv'):
 t,c,h,typ,n,s,e,k,d,b=l.split()
 if typ=='2' or (typ=='1' and h=='1' and int(n)+6<=100000):known.add(t)
Path('1RF-long.open').write_text(''.join(l for l in open('1RF-bank.open') if l.split()[0] not in known))
PY
echo '1c9f46b60363f755cce0627eda73630e8aa11b767359bcca9bdb605d73dc6b33  1RF-long.open' | sha256sum -c -
./far_mut 1RF-long.open 1RF-mut 2>1RF-mut.log
echo '2ecd4dff199a70e7f70d7a52cae36be42746e41328aac7ed64a960d0699d6f3d  1RF-mut.open' | sha256sum -c -
RAW54_COMPRESS=1 python3 periodic.py 1RF-mut.open RootOneRF
python3 extra_periodic.py RootOneRF
echo '3ef310c8d4c41353e217ffc64f300f14b07943c75d0562ce9b3f993151fa84f8  RootOneRF/remaining.open' | sha256sum -c -
echo '50aba10ecdabd659c8e04a3feeab52187dcfd339cb7fb1a7687fbccfe6f18304  RootOneRF/still.open' | sha256sum -c -
