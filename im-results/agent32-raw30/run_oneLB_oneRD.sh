#!/usr/bin/env bash
# Exact full Raw30/1LB/1RD candidate cut and source proof, reusing packed tools.
set -euo pipefail
label=${1:?branch label}
test "$label" = OneLBOneRD
root="1RB---1RC1RD0RD1LB1LB---------------"
prefix="${label,}"
export LEAN_PATH=.:deps
: "${LEAN:=$(command -v lean)}"
export LEAN
"$LEAN" --version
for mod in FastCut PackedZipper PackedCycle PackedCut; do
  "$LEAN" -o "$mod.olean" "$mod.lean"
done
g++ -std=c++17 -O3 discover.cpp -o discover
g++ -std=c++17 -O3 ngram.cpp -o ngram
./discover "$root" 500 8 "$prefix"
./ngram 8 10000 < "$prefix.open" > "$prefix.ngram" 2> "$prefix.remaining"
python3 run42.py < "$prefix.remaining" > "$prefix.run" 2> "$prefix.final"
test "$(wc -l < "$prefix.tsv")" = 107557
test "$(wc -l < "$prefix.open")" = 1416
test "$(wc -l < "$prefix.ngram")" = 1343
test "$(wc -l < "$prefix.run")" = 73
test ! -s "$prefix.final"
: > "$prefix-late.tsv"
: > oneLB-oneRD-extra.manifest
python3 extend_packed.py proof 600 "$root" "$label" "$prefix" 2000 oneLB-oneRD-extra.manifest
python3 build_dag.py proof "${JOBS:-2}"
(cd proof; export LEAN_PATH=.:..:../deps; "$LEAN" -o "Raw30${label}Root.olean" "Raw30${label}Root.lean")
