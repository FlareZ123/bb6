#!/usr/bin/env bash
set -euo pipefail
# Execute in this directory or a scratch copy. Supply the extracted original
# Lean dependency modules in ./deps and put Lean 4.36.0-rc2 on PATH.
# BANK_LEAN points to Raw54OneRDBank.lean from artifact 15257790728.
python3 - "${BANK_LEAN:?set BANK_LEAN}" <<'PY'
import ast,re,sys
s=open(sys.argv[1]).read()
a=[(r=='true',int(d),ast.literal_eval(v)) for r,d,v in re.findall(r'⟨(true|false),(\d+),by decide,(\[.*?\])⟩',s)]
assert len(a)==169
with open('bank.txt','w') as f:
 for r,d,v in a:
  assert len(v)==2*d
  f.write(str(int(r))+''.join('0123456789abcdefghijklmnopqrst'[x] for x in v)+'\n')
PY
for x in scan far_scan far_mut long_scan; do g++ -std=c++17 -O3 "$x.cpp" -o "$x"; done
./scan 500 6 first
export LEAN_PATH=.:deps
for x in ZeroLABase ZeroLAPrefix Raw54ZeroLAGrowth Raw54ZeroLAZeroLCGrowth; do lean -o "$x.olean" "$x.lean"; done
for spec in 'oneRD 1RD OneRD' 'zeroLE 0LE ZeroLE' 'zeroLC 0LC ZeroLC'; do
 read -r prefix move stem <<< "$spec"
 ./far_scan first.open "$prefix" "$move"
 ./far_mut "$prefix.open" "${prefix}mut"
 python3 periodic.py "${prefix}mut.open" "$stem"
 python3 compile.py "$stem"
 python3 cutgen.py "$prefix" "$move" "$stem" 180
 python3 compile.py "cut$stem" "$stem"
done
