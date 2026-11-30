#!/usr/bin/env bash
# Reuse the packed proof pipeline with the faster candidate selector.
set -euo pipefail
label=${1:?branch label}
case "$label" in
  OneLBOneLC) root="1RB---1RC1LC0RD1LB1LB---------------"; nodes=87805; open=6806; ng=5931; runs=875 ;;
  OneLBOneLD) root="1RB---1RC1LD0RD1LB1LB---------------"; nodes=128021; open=1389; ng=1265; runs=123 ;;
  OneLBZeroLD) root="1RB---1RC0LD0RD1LB1LB---------------"; nodes=96709; open=861; ng=804; runs=55 ;;
  OneLBZeroLA) root="1RB---1RC0LA0RD1LB1LB---------------"; nodes=189313; open=2432; ng=2258; runs=171 ;;
  OneLBZeroRA) root="1RB---1RC0RA0RD1LB1LB---------------"; nodes=94241; open=1589; ng=1509; runs=79 ;;
  OneLBOneRA) root="1RB---1RC1RA0RD1LB1LB---------------"; nodes=111829; open=2493; ng=2138; runs=353 ;;
  OneLBZeroRE) root="1RB---1RC0RE0RD1LB1LB---------------"; nodes=187993; open=4256; ng=4132; runs=123 ;;
  OneLBOneLA) root="1RB---1RC1LA0RD1LB1LB---------------"; nodes=230345; open=3907; ng=3435; runs=453 ;;
  *) echo "unsupported child: $label" >&2; exit 1 ;;
esac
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
g++ -std=c++17 -O3 run_fast.cpp -o run_fast
./discover "$root" 500 8 "$prefix"
./ngram 8 10000 < "$prefix.open" > "$prefix.ngram" 2> "$prefix.remaining"
./run_fast < "$prefix.remaining" > "$prefix.params" 2> "$prefix.final"
python3 replay_run.py "$prefix.remaining" "$prefix.params" > "$prefix.run"
test "$(wc -l < "$prefix.tsv")" = "$nodes"
test "$(wc -l < "$prefix.open")" = "$open"
test "$(wc -l < "$prefix.ngram")" = "$ng"
test "$(wc -l < "$prefix.run")" = "$runs"
: > "$prefix-late.tsv"
: > extra-child.manifest
if [[ "$label" == OneLBOneLD ]]; then
  "$LEAN" -o Raw30OneLBOneLDGrowth.olean Raw30OneLBOneLDGrowth.lean
  cat > extra-child.manifest <<'EOF'
1RB0RF1RC1LD0RD1LB1LB0LE0LA1LA0RC--- Raw30OneLBOneLDGrowth BB6.Agent32Raw30OneLBOneLDGrowth never
EOF
elif [[ "$label" == OneLBZeroLD ]]; then
  "$LEAN" -o Raw30OneLBZeroLDGrowth.olean Raw30OneLBZeroLDGrowth.lean
  cat > extra-child.manifest <<'EOF'
1RB1RF1RC0LD0RD1LB1LB1LE0RA0LE1RA--- Raw30OneLBZeroLDGrowth BB6.Agent32Raw30OneLBZeroLDGrowth.RA never
1RB1RF1RC0LD0RD1LB1LB1LE0RF0LE1RA--- Raw30OneLBZeroLDGrowth BB6.Agent32Raw30OneLBZeroLDGrowth.RF never
EOF
elif [[ "$label" == OneLBZeroLA ]]; then
  bash check_zeroLA_macro.sh
  cat > extra-child.manifest <<'EOF'
1RB0LE1RC0LA0RD1LB1LB0RF1RB0LB1RA--- Raw30OneLBZeroLAMacro6 BB6.Agent32Raw30OneLBZeroLAMacro6 never
1RB0LE1RC0LA0RD1LB1LB1RE1RF0LC0RA--- Raw30OneLBZeroLAMacro9 BB6.Agent32Raw30OneLBZeroLAMacro9 never
EOF
  ./discover "1RB1LE1RC0LA0RD1LB1LB1RF0RB0LE0RC---" 1000 8 "$prefix-late"
elif [[ "$label" == OneLBZeroRA ]]; then
  "$LEAN" -o Raw30OneLBZeroRAGrowth.olean Raw30OneLBZeroRAGrowth.lean
  cat > extra-child.manifest <<'EOF'
1RB0LE1RC0RA0RD1LB1LB1RE1LA0LF1LE--- Raw30OneLBZeroRAGrowth BB6.Agent32Raw30OneLBZeroRAGrowth never
EOF
elif [[ "$label" == OneLBOneLA ]]; then
  cat > hard-runs.manifest <<'EOF'
1RB0LA1RC1LA0RD1LB1LB0RE0RF0LB0LA--- 6 5 2
1RB0LA1RC1LA0RD1LB1LB0RE1RF0LB0RC--- 6 5 2
1RB0LA1RC1LA0RD1LB1LB0RE1RF0LB1RC--- 6 5 2
1RB0LA1RC1LA0RD1LB1LB0RE1RF0LF1RC--- 6 5 2
1RB0LA1RC1LA0RD1LB1LB1RE0RF0LE1RA--- 3 4 2
1RB0LA1RC1LA0RD1LB1LB1RE0RF0RB1RA--- 4 4 2
1RB0LA1RC1LA0RD1LB1LB1RE0RF1RB1RA--- 3 4 2
EOF
  j=0
  while read -r table k t m; do
    name="OneLBOneLARun$j"
    python3 alternating_run_cert.py "$table" "$k" "$t" "$m" "$name" 20000 run
    "$LEAN" -o "Raw30$name.olean" "Raw30$name.lean"
    echo "$table Raw30$name BB6.Agent32Raw30$name.M0 safe" >> extra-child.manifest
    j=$((j+1))
  done < hard-runs.manifest
  while read -r id table; do
    if ! grep -q "^$table " hard-runs.manifest; then
      ./discover "$table" 20000 8 late-candidate
      test "$(wc -l < late-candidate.tsv)" = 1
      awk '$3 != 0 {print}' late-candidate.tsv >> "$prefix-late.tsv"
    fi
  done < "$prefix.final"
  test "$(wc -l < "$prefix-late.tsv")" = 12
elif [[ "$label" == OneLBZeroRE ]]; then
  python3 alternating_run_cert.py 1RB0RA1RC0RE0RD1LB1LB---1RA0LF1LE1LF 4 3 8 OneLBZeroREAlt
  "$LEAN" -o Raw30OneLBZeroREAlt.olean Raw30OneLBZeroREAlt.lean
  cat > extra-child.manifest <<'EOF'
1RB0RA1RC0RE0RD1LB1LB---1RA0LF1LE1LF Raw30OneLBZeroREAlt BB6.Agent32Raw30OneLBZeroREAlt.M0 safe
EOF
elif [[ "$label" == OneLBOneRA ]]; then
  python3 specialize.py 2
  sed 's/WIDTH/2/g' BlockPair.template.lean > BlockPair2.lean
  for mod in BlockMacro2 BlockFAR2 BlockFARBridge2 BlockPair2 Raw30OneLBOneRAMacro0 Raw30OneLBOneRAMacro1; do
    "$LEAN" -o "$mod.olean" "$mod.lean"
  done
  cat > extra-child.manifest <<'EOF'
1RB1RE1RC1RA0RD1LB1LB---1LE0LF0RA1LF Raw30OneLBOneRAMacro0 BB6.Agent32Raw30OneLBOneRAMacro0 never
1RB1RE1RC1RA0RD1LB1LB---1LE0LF0RB1LF Raw30OneLBOneRAMacro1 BB6.Agent32Raw30OneLBOneRAMacro1 never
EOF
fi
{ cut -d' ' -f1 extra-child.manifest; cut -d' ' -f1 "$prefix-late.tsv"; } | sort > expected-final
awk '{print $2}' "$prefix.final" | sort > actual-final
diff -u expected-final actual-final
python3 extend_packed.py proof 600 "$root" "$label" "$prefix" 2000 extra-child.manifest
python3 build_dag.py proof "${JOBS:-2}"
(cd proof; export LEAN_PATH=.:..:../deps; "$LEAN" -o "Raw30${label}Root.olean" "Raw30${label}Root.lean")
