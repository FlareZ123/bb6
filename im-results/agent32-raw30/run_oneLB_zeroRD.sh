#!/usr/bin/env bash
# Exact original-source Cover for the C1=1LB / B1=0RD six-hole cylinder.
# Run in a clean directory prepared from the existing Raw30 tool archives and
# pinned source-level dependency artifact. No native_decide or sorry.
set -euo pipefail
label=${1:?branch label}
test "$label" = OneLBZeroRD
root="1RB---1RC0RD0RD1LB1LB---------------"
prefix="${label,}"
export LEAN_PATH=.:deps
: "${LEAN:=$(command -v lean)}"
export LEAN
"$LEAN" --version
for mod in FastCut PackedZipper PackedCycle PackedCut AsymNGram Raw30OneLBQuadGrowth Raw30OneLBWide; do
  "$LEAN" -o "$mod.olean" "$mod.lean"
done
g++ -std=c++17 -O3 discover.cpp -o discover
g++ -std=c++17 -O3 ngram.cpp -o ngram
./discover "$root" 500 8 "$prefix"
./ngram 8 10000 < "$prefix.open" > "$prefix.ngram" 2> "$prefix.final"
: > "$prefix.run"
: > "$prefix-late.tsv"
cat > oneLB-extra.manifest <<'EOF'
1RB---1RC0RD0RD1LB1LB0RE1LE0LF0RB0LA Raw30OneLBQuadGrowth BB6.Agent32Raw30OneLBQuadGrowth.RB never
1RB---1RC0RD0RD1LB1LB0RE1LE0LF0RC0LA Raw30OneLBQuadGrowth BB6.Agent32Raw30OneLBQuadGrowth.RC never
1RB---1RC0RD0RD1LB1LB0RE1LE0LF0RD0LA Raw30OneLBQuadGrowth BB6.Agent32Raw30OneLBQuadGrowth.RD0 never
1RB---1RC0RD0RD1LB1LB0RE1LE0LF1RD0LA Raw30OneLBQuadGrowth BB6.Agent32Raw30OneLBQuadGrowth.RD1 never
1RB1LF1RC0RD0RD1LB1LB1RE1LA0RC0LE--- Raw30OneLBWide BB6.Agent32Raw30OneLBWide never
EOF
# Require exact table-key equality, not merely matching leaf counts.
cut -d' ' -f1 oneLB-extra.manifest | sort > expected-final
sort "$prefix.final" > actual-final
diff -u expected-final actual-final
test "$(wc -l < "$prefix.tsv")" = 71157
test "$(wc -l < "$prefix.ngram")" = 440
python3 extend_packed.py proof 600 "$root" "$label" "$prefix" 2000 oneLB-extra.manifest
python3 build_dag.py proof "${JOBS:-2}"
(cd proof; export LEAN_PATH=.:..:../deps; "$LEAN" -o "Raw30${label}Root.olean" "Raw30${label}Root.lean")
