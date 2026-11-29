#!/usr/bin/env bash
# Generate one independent E0 branch, using exact source checker inputs.
set -euo pipefail
move=${1:?E0 move}
B=${2:-100000}
[[ "$move" =~ ^[01][LR][A-F]$ ]] || exit 2
if [[ ${move:0:1} == 1 ]]; then stem=One${move:1}; else stem=Zero${move:1}; fi
prefix=${stem,}
for x in scan far_scan far_mut long_scan; do g++ -std=c++17 -O3 "$x.cpp" -o "$x"; done
echo '9c556a4c8b69e01e36e440ee8f074eb8d1a72447c0fbc7790ed80a16ff62a542  bank.txt' | sha256sum -c -
./scan 500 6 first
echo 'cd079ada19c9508e2847f15db5c6f14dff58b920f7e02943e2039344c66116be  first.tsv' | sha256sum -c -
./far_scan first.open "$prefix" "$move"
./far_mut "$prefix.open" "${prefix}mut" 2>mutation.log
./long_scan "${prefix}mut.open" 20000 > othermut.long
python3 - "$prefix" "$B" <<'PY'
import sys
from pathlib import Path
prefix,B=sys.argv[1],int(sys.argv[2])
known=set()
for l in open('othermut.long'):
 t,c,h,typ,n,s,e,k,d,b=l.split()
 if typ=='2' or (typ=='1' and h=='1' and int(n)+6<=B):known.add(t)
Path(prefix+'period.open').write_text(''.join(l for l in open(prefix+'mut.open') if l.split()[0] not in known))
PY
RAW54_COMPRESS=1 python3 periodic.py "${prefix}period.open" "$stem"
python3 extra_periodic.py "$stem"
if [[ "$move" == 1RB && "$B" == 100000 ]]; then python3 generate_late.py .; fi
python3 cutgen.py "$prefix" "$move" "$stem" 180 "$B"
