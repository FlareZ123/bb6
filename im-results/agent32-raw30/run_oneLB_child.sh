#!/usr/bin/env bash
# Reuse the packed proof pipeline with the faster candidate selector.
set -euo pipefail
label=${1:?branch label}
case "$label" in
  OneREOneLA) root="1RB---1RC---0RD1RE1LB---1LA---------"; nodes=1066513; open=36295; ng=32121; runs=4070 ;;
  OneREOneRD) root="1RB---1RC---0RD1RE1LB---1RD---------"; nodes=725209; open=35387; ng=32868; runs=2426 ;;
  OneREOneRF) root="1RB---1RC---0RD1RE1LB---1RF---------"; nodes=646417; open=32649; ng=31291; runs=1292 ;;
  OneREOneLD) root="1RB---1RC---0RD1RE1LB---1LD---------"; nodes=890521; open=39996; ng=36765; runs=3158 ;;
  OneREZeroLA) root="1RB---1RC---0RD1RE1LB---0LA---------"; nodes=602041; open=23437; ng=20694; runs=2686 ;;
  OneREOneLB) root="1RB---1RC---0RD1RE1LB---1LB---------"; nodes=624721; open=29707; ng=27575; runs=2075 ;;
  OneREZeroRF) root="1RB---1RC---0RD1RE1LB---0RF---------"; nodes=467641; open=21958; ng=21220; runs=673 ;;
  OneREZeroLF) root="1RB---1RC---0RD1RE1LB---0LF---------"; nodes=770881; open=40197; ng=38111; runs=2041 ;;
  OneREZeroLB) root="1RB---1RC---0RD1RE1LB---0LB---------"; nodes=495073; open=24821; ng=23641; runs=1157 ;;
  OneREZeroLD) root="1RB---1RC---0RD1RE1LB---0LD---------"; nodes=566953; open=22468; ng=20622; runs=1811 ;;
  OneREZeroLE) root="1RB---1RC---0RD1RE1LB---0LE---------"; nodes=348169; open=8039; ng=7637; runs=400 ;;
  OneREOneLC) root="1RB---1RC---0RD1RE1LB---1LC---------"; nodes=435169; open=14687; ng=13853; runs=833 ;;
  OneREOneLE) root="1RB---1RC---0RD1RE1LB---1LE---------"; nodes=512065; open=9654; ng=9144; runs=503 ;;
  ZeroREOneLD) root="1RB---1RC---0RD0RE1LB---1LD---------"; nodes=1173961; open=50911; ng=47946; runs=2644 ;;
  ZeroREOneLF) root="1RB---1RC---0RD0RE1LB---1LF---------"; nodes=1320721; open=61162; ng=59095; runs=1900 ;;
  ZeroREOneRD) root="1RB---1RC---0RD0RE1LB---1RD---------"; nodes=719593; open=28835; ng=27231; runs=1511 ;;
  ZeroREOneLE) root="1RB---1RC---0RD0RE1LB---1LE---------"; nodes=822433; open=23427; ng=21738; runs=1638 ;;
  ZeroREOneRF) root="1RB---1RC---0RD0RE1LB---1RF---------"; nodes=567025; open=27035; ng=26024; runs=939 ;;
  ZeroREZeroLE) root="1RB---1RC---0RD0RE1LB---0LE---------"; nodes=430249; open=7648; ng=7154; runs=488 ;;
  ZeroREZeroRF) root="1RB---1RC---0RD0RE1LB---0RF---------"; nodes=304273; open=10279; ng=9855; runs=405 ;;
  ZeroREOneLC) root="1RB---1RC---0RD0RE1LB---1LC---------"; nodes=392761; open=12438; ng=12077; runs=350 ;;
  ZeroREOneLA) root="1RB---1RC---0RD0RE1LB---1LA---------"; nodes=576961; open=22686; ng=21156; runs=1472 ;;
  ZeroREZeroLD) root="1RB---1RC---0RD0RE1LB---0LD---------"; nodes=762889; open=34539; ng=32337; runs=2176 ;;
  ZeroREZeroLF) root="1RB---1RC---0RD0RE1LB---0LF---------"; nodes=731809; open=33407; ng=32247; runs=1137 ;;
  ZeroLAZeroLE) root="1RB0LE1RC---0RD0LA1LB---------------"; nodes=684313; open=10853; ng=9573; runs=1269 ;;
  ZeroLAZeroRE) root="1RB0RE1RC---0RD0LA1LB---------------"; nodes=337633; open=5366; ng=4998; runs=363 ;;
  ZeroLAOneLE) root="1RB1LE1RC---0RD0LA1LB---------------"; nodes=1211017; open=25307; ng=22238; runs=2994 ;;
  ZeroLAZeroLB) root="1RB0LB1RC---0RD0LA1LB---------------"; nodes=150097; open=1965; ng=1841; runs=123 ;;
  ZeroLAOneLB) root="1RB1LB1RC---0RD0LA1LB---------------"; nodes=152945; open=1655; ng=1493; runs=159 ;;
  ZeroLAOneLD) root="1RB1LD1RC---0RD0LA1LB---------------"; nodes=196937; open=1372; ng=1146; runs=224 ;;
  ZeroLAOneRD) root="1RB1RD1RC---0RD0LA1LB---------------"; nodes=237981; open=3274; ng=2760; runs=512 ;;
  ZeroLAOneLA) root="1RB1LA1RC---0RD0LA1LB---------------"; nodes=205153; open=9966; ng=9258; runs=692 ;;
  ZeroLAOneRE) root="1RB1RE1RC---0RD0LA1LB---------------"; nodes=430417; open=9281; ng=8719; runs=560 ;;
  ZeroLAZeroLD) root="1RB0LD1RC---0RD0LA1LB---------------"; nodes=127661; open=683; ng=575; runs=108 ;;
  ZeroLAOneLC) root="1RB1LC1RC---0RD0LA1LB---------------"; nodes=110837; open=2256; ng=2056; runs=200 ;;
  OneLCOneLE) root="1RB---1RC---0RD1LC1LB1LE------------"; nodes=358393; open=26162; ng=24869; runs=1278 ;;
  OneLCOneRE) root="1RB---1RC---0RD1LC1LB1RE------------"; nodes=679081; open=47933; ng=43810; runs=4060 ;;
  OneLCZeroLE) root="1RB---1RC---0RD1LC1LB0LE------------"; nodes=316825; open=19540; ng=18853; runs=675 ;;
  OneLBOneLC) root="1RB---1RC1LC0RD1LB1LB---------------"; nodes=87805; open=6806; ng=5931; runs=875 ;;
  OneLBOneLD) root="1RB---1RC1LD0RD1LB1LB---------------"; nodes=128021; open=1389; ng=1265; runs=123 ;;
  OneLBZeroLD) root="1RB---1RC0LD0RD1LB1LB---------------"; nodes=96709; open=861; ng=804; runs=55 ;;
  OneLBZeroLA) root="1RB---1RC0LA0RD1LB1LB---------------"; nodes=189313; open=2432; ng=2258; runs=171 ;;
  OneLBZeroRA) root="1RB---1RC0RA0RD1LB1LB---------------"; nodes=94241; open=1589; ng=1509; runs=79 ;;
  OneLBOneRA) root="1RB---1RC1RA0RD1LB1LB---------------"; nodes=111829; open=2493; ng=2138; runs=353 ;;
  OneLBZeroRE) root="1RB---1RC0RE0RD1LB1LB---------------"; nodes=187993; open=4256; ng=4132; runs=123 ;;
  OneLBOneLA) root="1RB---1RC1LA0RD1LB1LB---------------"; nodes=230345; open=3907; ng=3435; runs=453 ;;
  OneLBZeroLE) root="1RB---1RC0LE0RD1LB1LB---------------"; nodes=718297; open=17979; ng=17132; runs=831 ;;
  OneLBOneLE) root="1RB---1RC1LE0RD1LB1LB---------------"; nodes=901057; open=25774; ng=23803; runs=1957 ;;
  OneLBOneRE) root="1RB---1RC1RE0RD1LB1LB---------------"; nodes=286945; open=8396; ng=7977; runs=408 ;;
  ZeroLDOneRE) root="1RB---1RC---0RD0LD1LB1RE------------"; nodes=394273; open=8658; ng=8135; runs=511 ;;
  ZeroLDOneLE) root="1RB---1RC---0RD0LD1LB1LE------------"; nodes=958561; open=15913; ng=14605; runs=1274 ;;
  ZeroLDZeroLE) root="1RB---1RC---0RD0LD1LB0LE------------"; nodes=529225; open=7327; ng=6826; runs=493 ;;
  ZeroLDOneLA) root="1RB---1RC---0RD0LD1LB1LA------------"; nodes=397217; open=5997; ng=5033; runs=941 ;;
  ZeroLDOneRD) root="1RB---1RC---0RD0LD1LB1RD------------"; nodes=162341; open=4145; ng=3939; runs=204 ;;
  ZeroLDZeroRE) root="1RB---1RC---0RD0LD1LB0RE------------"; nodes=265969; open=5259; ng=5005; runs=244 ;;
  ZeroLDZeroLA) root="1RB---1RC---0RD0LD1LB0LA------------"; nodes=137501; open=2660; ng=2177; runs=483 ;;
  ZeroLDZeroLB) root="1RB---1RC---0RD0LD1LB0LB------------"; nodes=88333; open=1216; ng=1172; runs=44 ;;
  ZeroLDOneLB) root="1RB---1RC---0RD0LD1LB1LB------------"; nodes=87269; open=596; ng=546; runs=48 ;;
  OneLCZeroRA) root="1RB---1RC---0RD1LC1LB0RA------------"; nodes=169901; open=4945; ng=4544; runs=400 ;;
  OneLCZeroRB) root="1RB---1RC---0RD1LC1LB0RB------------"; nodes=136521; open=4468; ng=4209; runs=256 ;;
  OneLCOneRA) root="1RB---1RC---0RD1LC1LB1RA------------"; nodes=243229; open=15910; ng=14299; runs=1594 ;;
  OneLCOneLA) root="1RB---1RC---0RD1LC1LB1LA------------"; nodes=163969; open=9838; ng=8889; runs=942 ;;
  OneLCZeroRE) root="1RB---1RC---0RD1LC1LB0RE------------"; nodes=470449; open=18336; ng=17189; runs=1129 ;;
  OneLCOneRD) root="1RB---1RC---0RD1LC1LB1RD------------"; nodes=133133; open=16997; ng=16508; runs=482 ;;
  OneLCOneRB) root="1RB---1RC---0RD1LC1LB1RB------------"; nodes=131525; open=7187; ng=6578; runs=604 ;;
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
bound=2000
if [[ "$label" == OneREZeroLF || "$label" == OneREZeroRF || "$label" == OneREOneLB ]]; then bound=30000; fi
if [[ "$label" == OneREZeroLB || "$label" == OneREOneLD || "$label" == OneREOneLA ]]; then bound=24000000; fi
if [[ "$label" == OneREZeroLD ]]; then bound=200000; fi
if [[ "$label" == OneREZeroLA || "$label" == OneREOneRF || "$label" == OneREOneRD ]]; then bound=20000; fi
if [[ "$label" == ZeroREOneLD ]]; then bound=100000; fi
if [[ "$label" == ZeroREOneLF ]]; then bound=400000; fi
if [[ "$label" == ZeroREOneRD || "$label" == ZeroREOneLE || "$label" == ZeroREOneRF || "$label" == ZeroREZeroRF || "$label" == ZeroREOneLC || "$label" == ZeroREZeroLD || "$label" == ZeroREZeroLF || "$label" == ZeroREOneLA ]]; then bound=20000; fi
if [[ "$label" == ZeroLAOneLA || "$label" == ZeroLAOneLE ]]; then bound=20000; fi
if [[ "$label" == OneLCOneLE ]]; then bound=150000000000; fi
if [[ "$label" == OneLCOneRE || "$label" == ZeroLDOneLE || "$label" == ZeroLDOneRE || "$label" == OneLCZeroRB || "$label" == OneLCOneLA || "$label" == OneLCOneRD ]]; then bound=20000; fi
if [[ "$label" == OneREOneLB ]]; then
  while read -r table; do
    ./discover "$table" 30000 8 "$prefix-splice"
    test "$(wc -l < "$prefix-splice.tsv")" = 25
    python3 splice_raw30_cut.py "$prefix" "$prefix-splice" "$table"
  done < OneREOneLB-splits.tsv
fi
if [[ "$label" == OneREZeroLD ]]; then
  while read -r ty t table; do
    [[ "$ty" == 1 && "$table" == *---*---* ]] || continue
    ./discover "$table" 200000 8 "$prefix-splice"
    test "$(wc -l < "$prefix-splice.tsv")" = 25
    python3 splice_raw30_cut.py "$prefix" "$prefix-splice" "$table"
  done < OneREZeroLD-late.tsv
fi
if [[ "$label" == ZeroREZeroLF ]]; then
  late_split="1RB0LA1RC---0RD0RE1LB1RB0LF1RA1LA---"
  ./discover "$late_split" 20000 8 "$prefix-splice"
  test "$(wc -l < "$prefix-splice.tsv")" = 25
  python3 splice_raw30_cut.py "$prefix" "$prefix-splice" "$late_split"
fi
if [[ "$label" == ZeroLDOneLA ]]; then
  bound=20000
  late_split="1RB0LA1RC1RE0RD0LD1LB1LA1RF---0RB---"
  ./discover "$late_split" 20000 8 "$prefix-splice"
  test "$(wc -l < "$prefix-splice.tsv")" = 25
  python3 splice_raw30_cut.py "$prefix" "$prefix-splice" "$late_split"
fi
if [[ "$label" == OneLCOneLA ]]; then
  late_split="1RB---1RC0RE0RD1LC1LB1LA---0RF1LF0LC"
  ./discover "$late_split" 20000 8 "$prefix-splice"
  test "$(wc -l < "$prefix-splice.tsv")" = 25
  python3 splice_raw30_cut.py "$prefix" "$prefix-splice" "$late_split"
fi
if [[ "$label" == OneLCOneRD ]]; then
  late_split="1RB---1RC0LE0RD1LC1LB1RD---0LF1RF0RD"
  ./discover "$late_split" 10000 8 "$prefix-splice"
  test "$(wc -l < "$prefix-splice.tsv")" = 25
  python3 splice_raw30_cut.py "$prefix" "$prefix-splice" "$late_split"
fi
./ngram 8 10000 < "$prefix.open" > "$prefix.ngram" 2> "$prefix.remaining"
./run_fast < "$prefix.remaining" > "$prefix.params" 2> "$prefix.final"
python3 replay_run.py "$prefix.remaining" "$prefix.params" > "$prefix.run"
test "$(wc -l < "$prefix.tsv")" = "$nodes"
test "$(wc -l < "$prefix.open")" = "$open"
test "$(wc -l < "$prefix.ngram")" = "$ng"
test "$(wc -l < "$prefix.run")" = "$runs"
: > "$prefix-late.tsv"
: > extra-child.manifest
if [[ "$label" == OneREZeroLB ]]; then
  for mod in SweepPumping Raw30OneREZeroLBR0 Raw30OneREZeroLBR1 Raw30OneREZeroLBR2 Raw30OneREZeroLBR3 Raw30OneREZeroLBR4 Raw30OneREZeroLBR567 Raw30OneREZeroLBR8 Raw30OneREZeroLBDouble; do
    "$LEAN" -o "$mod.olean" "$mod.lean"
  done
  cat > extra-child.manifest <<'EOF'
1RB1LF1RC0LA0RD1RE1LB0LB0LB1LE---1LB Raw30OneREZeroLBR0 BB6.Agent32Raw30OneREZeroLBR0 safe
1RB0LE1RC1LA0RD1RE1LB---0LB1RF1LB0RC Raw30OneREZeroLBR1 BB6.Agent32Raw30OneREZeroLBR1 never
1RB1LD1RC0LD0RD1RE1LB0LA0LB0RF0RE--- Raw30OneREZeroLBR2 BB6.Agent32Raw30OneREZeroLBR2 never
1RB---1RC0LE0RD1RE1LB0RF0LB1RD0RA0LB Raw30OneREZeroLBR3 BB6.Agent32Raw30OneREZeroLBR3 never
1RB0RF1RC0LE0RD1RE1LB---0LB1RF1LB1RA Raw30OneREZeroLBR4 BB6.Agent32Raw30OneREZeroLBR4 never
1RB---1RC1LE0RD1RE1LB0LB0LB0RF---1RD Raw30OneREZeroLBDouble BB6.Agent32Raw30OneREZeroLBDouble safe
1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0LB Raw30OneREZeroLBR567 BB6.Agent32Raw30OneREZeroLBR567.R5 never
1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0RB Raw30OneREZeroLBR567 BB6.Agent32Raw30OneREZeroLBR567.R6 never
1RB---1RC1LE0RD1RE1LB0RC0LB1LF0LA0LC Raw30OneREZeroLBR567 BB6.Agent32Raw30OneREZeroLBR567.R7 never
1RB0LA1RC1LF0RD1RE1LB1RA0LB0RB---1LD Raw30OneREZeroLBR8 BB6.Agent32Raw30OneREZeroLBR8 never
EOF
  while read -r ty t table extra; do
    [[ "$ty" == 0 || "$table" == *---*---* ]] && continue
    ./discover "$table" 2000 8 "$prefix-single"
    test "$(wc -l < "$prefix-single.tsv")" = 1
    cat "$prefix-single.tsv" >> "$prefix-late.tsv"
  done < OneREZeroLB-late.tsv
  test "$(wc -l < "$prefix-late.tsv")" = 13
elif [[ "$label" == OneREZeroLD ]]; then
  for mod in SweepPumping Agent46AutoPump Agent46AutoPumpN Raw30OneREZeroLDR1Core Raw30OneREZeroLDR0 Raw30OneREZeroLDR1 Raw30OneREZeroLDR2 Raw30OneREZeroLDR3 Raw30OneREZeroLDR4; do
    "$LEAN" -o "$mod.olean" "$mod.lean"
  done
  cat > extra-child.manifest <<'EOF'
1RB1LD1RC0LD0RD1RE1LB0LA0LD1RF0RB--- Raw30OneREZeroLDR0 BB6.Agent32Raw30OneREZeroLDR0 never
1RB---1RC1RF0RD1RE1LB1LD0LD0RB1RA0LF Raw30OneREZeroLDR1 BB6.Agent32Raw30OneREZeroLDR1 never
1RB1LD1RC---0RD1RE1LB1LF0LD0RB0LA0RC Raw30OneREZeroLDR2 BB6.Agent32Raw30OneREZeroLDR2 never
1RB0LB1RC---0RD1RE1LB1LF0LD1RA0RA0LF Raw30OneREZeroLDR3 BB6.Agent32Raw30OneREZeroLDR3 never
1RB---1RC0LB0RD1RE1LB1RF0LD1RD0RE0RA Raw30OneREZeroLDR4 BB6.Agent32Raw30OneREZeroLDR4 never
EOF
  while read -r ty t table; do
    [[ "$ty" == 0 || "$table" == *---*---* ]] && continue
    ./discover "$table" 200000 8 "$prefix-single"
    test "$(wc -l < "$prefix-single.tsv")" = 1
    cat "$prefix-single.tsv" >> "$prefix-late.tsv"
  done < OneREZeroLD-late.tsv
elif [[ "$label" == OneREOneLE ]]; then
  for mod in SweepPumping Agent46AutoPump Raw30OneREOneLEPumps Raw30OneREOneLETernary Raw30OneREOneLER0Low3 Raw30OneREOneLER0Low5 Raw30OneREOneLER0 Raw30OneREOneLER2 Raw30OneREOneLEAdapters; do
    "$LEAN" -o "$mod.olean" "$mod.lean"
  done
  cat > extra-child.manifest <<'EOF'
1RB1LA1RC0RF0RD1RE1LB0LB1LE0LA---0RE Raw30OneREOneLER0 BB6.Agent32Raw30OneREOneLER0 never
1RB0LA1RC1LA0RD1RE1LB1RF1LE0LB0RA--- Raw30OneREOneLEPumps BB6.Agent32Raw30OneREOneLEPumps.R1 never
1RB---1RC0LC0RD1RE1LB0RF1LE0LF0LB0RA Raw30OneREOneLER2 BB6.Agent32Raw30OneREOneLER2 never
1RB1RE1RC1RA0RD1RE1LB---1LE0LF0RA1LF Raw30OneREOneLEAdapters BB6.Agent32Raw30OneREOneLEAdapters.R3 never
1RB1RE1RC1RA0RD1RE1LB---1LE0LF0RB1LF Raw30OneREOneLEAdapters BB6.Agent32Raw30OneREOneLEAdapters.R4 never
1RB---1RC0LB0RD1RE1LB0LD1LE0RF0RA1RD Raw30OneREOneLEPumps BB6.Agent32Raw30OneREOneLEPumps.R5 never
1RB0LA1RC---0RD1RE1LB1RA1LE1LF1RA0LC Raw30OneREOneLEPumps BB6.Agent32Raw30OneREOneLEPumps.R6 never
EOF
elif [[ "$label" == OneREZeroLE ]]; then
  for mod in SweepPumping Raw30OneREZeroLECounter Raw30OneREZeroLEAdapters; do
    "$LEAN" -o "$mod.olean" "$mod.lean"
  done
  cat > extra-child.manifest <<'EOF'
1RB---1RC0LF0RD1RE1LB1RA0LE1RD0RA0LF Raw30OneREZeroLEAdapters BB6.Agent32Raw30OneREZeroLEAdapters.RA never
1RB---1RC0LF0RD1RE1LB1RA0LE1RD0RB0LF Raw30OneREZeroLEAdapters BB6.Agent32Raw30OneREZeroLEAdapters.RB never
EOF
elif [[ "$label" == OneREOneLC ]]; then
  ./discover "1RB0LD1RC---0RD1RE1LB1LF1LC0RE0LA0LE" 2000 8 "$prefix-single"
  test "$(wc -l < "$prefix-single.tsv")" = 1
  cat "$prefix-single.tsv" >> "$prefix-late.tsv"
elif [[ "$label" == OneLBOneLD ]]; then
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
elif [[ "$label" == OneLCOneRA ]]; then
  for t in 1RB0RE1RC1LF0RD1LC1LB1RA---1RD0LB0LF 1RB1RE1RC1RA0RD1LC1LB1RA---0LF1LC1LE; do
    ./discover "$t" 2000 8 "$prefix-single"
    test "$(wc -l < "$prefix-single.tsv")" = 1
    cat "$prefix-single.tsv" >> "$prefix-late.tsv"
  done
  for mod in Radix Binary Overlap FAR; do
    "$LEAN" -o Raw30OneLCOneRA$mod.olean Raw30OneLCOneRA$mod.lean
  done
  cat > extra-child.manifest <<'EOF'
1RB0LC1RC1RE0RD1LC1LB1RA---1RF1RA0LC Raw30OneLCOneRARadix BB6.Agent32Raw30OneLCOneRARadix.R0 never
1RB0LC1RC1RE0RD1LC1LB1RA---1RF1RA1LD Raw30OneLCOneRARadix BB6.Agent32Raw30OneLCOneRARadix.R1 never
1RB1LE1RC1RE0RD1LC1LB1RA---1RF1RA0LC Raw30OneLCOneRARadix BB6.Agent32Raw30OneLCOneRARadix.R2 never
1RB0RE1RC---0RD1LC1LB1RA1LF0RE0LF1RA Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B0 never
1RB0RE1RC---0RD1LC1LB1RA1LF0RE0LF1LC Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B1 never
1RB0RE1RC---0RD1LC1LB1RA1LF1RE1RB0LF Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B2 never
1RB0RE1RC---0RD1LC1LB1RA1LF1RE0LC0LF Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B3 never
1RB0RE1RC---0RD1LC1LB1RA1LF1RE0LD0LF Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B4 never
1RB1RE1RC---0RD1LC1LB1RA1LF0RE0LF1RB Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B5 never
1RB1RE1RC---0RD1LC1LB1RA1LF0RE0LF0LC Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B6 never
1RB1RE1RC---0RD1LC1LB1RA1LF0RE0LF0LD Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B7 never
1RB1RE1RC0LB0RD1LC1LB1RA---0RF1LB1RF Raw30OneLCOneRABinary BB6.Agent32Raw30OneLCOneRABinary.B8 never
1RB1RE1RC0LC0RD1LC1LB1RA1RD0RF---0LD Raw30OneLCOneRAOverlap BB6.Agent32Raw30OneLCOneRAOverlap never
1RB1RE1RC0LC0RD1LC1LB1RA1RD0RF---1LD Raw30OneLCOneRAFAR BB6.Agent32Raw30OneLCOneRAFAR.F0 never
1RB1RE1RC---0RD1LC1LB1RA1RA1RF1LF0LC Raw30OneLCOneRAFAR BB6.Agent32Raw30OneLCOneRAFAR.F1 never
EOF
elif [[ "$label" == OneLCOneLA ]]; then
  for t in 1RB1RE1RC1RA0RD1LC1LB1LA1LE0LF---0LA 1RB1LF1RC1LE0RD1LC1LB1LA1LD1RE---0LC 1RB1LF1RC1RE0RD1LC1LB1LA---1RA0RC0LD 1RB1LF1RC1RE0RD1LC1LB1LA1LD1RE---0LC 1RB0LD1RC1RE0RD1LC1LB1LA1RB1RF---0LD 1RB1LE1RC1RE0RD1LC1LB1LA1RB1RF---0LD; do
    ./discover "$t" 20000 8 "$prefix-single"
    test "$(wc -l < "$prefix-single.tsv")" = 1
    cat "$prefix-single.tsv" >> "$prefix-late.tsv"
  done
  "$LEAN" -o Raw30OneLCOneLARuns.olean Raw30OneLCOneLARuns.lean
  cat > extra-child.manifest <<'EOF'
1RB0LC1RC0RE0RD1LC1LB1LA---1RF1RA1LF Raw30OneLCOneLARuns BB6.Agent32Raw30OneLCOneLARuns never
EOF
elif [[ "$label" == OneLCZeroRE ]]; then
  for t in 1RB1RE1RC---0RD1LC1LB0RE1LF1RA0LA0LF 1RB1RE1RC0LB0RD1LC1LB0RE1RF1RA1RD--- 1RB---1RC0LF0RD1LC1LB0RE0LB1RD0LE0LA 1RB0LB1RC0LA0RD1LC1LB0RE1RF1RE1RD--- 1RB1RA1RC1RE0RD1LC1LB0RE---0LF1RA1LF 1RB1RF1RC---0RD1LC1LB0RE1LE1LF1RA0LF; do
    ./discover "$t" 10000 8 "$prefix-single"
    test "$(wc -l < "$prefix-single.tsv")" = 1
    cat "$prefix-single.tsv" >> "$prefix-late.tsv"
  done
  "$LEAN" -o Raw30OneLCOneRDCounter.olean Raw30OneLCOneRDCounter.lean
  for mod in Radix Binary Sweep; do
    "$LEAN" -o Raw30OneLCZeroRE$mod.olean Raw30OneLCZeroRE$mod.lean
  done
  cat > extra-child.manifest <<'EOF'
1RB1RF1RC1RA0RD1LC1LB0RE---1LA1LE0LC Raw30OneLCZeroRERadix BB6.Agent32Raw30OneLCZeroRERadix.Pair.V0 never
1RB1RF1RC1RA0RD1LC1LB0RE---1LA1LF0LC Raw30OneLCZeroRERadix BB6.Agent32Raw30OneLCZeroRERadix.Pair.V1 never
1RB1LB1RC1RF0RD1LC1LB0RE---1LA1RA0LC Raw30OneLCZeroRERadix BB6.Agent32Raw30OneLCZeroRERadix.Triple.V0 never
1RB0LC1RC1RF0RD1LC1LB0RE---1LA1RA0LC Raw30OneLCZeroRERadix BB6.Agent32Raw30OneLCZeroRERadix.Triple.V1 never
1RB1LB1RC1RF0RD1LC1LB0RE---0LF1RA0LC Raw30OneLCZeroRERadix BB6.Agent32Raw30OneLCZeroRERadix.TripleFrame.V0 never
1RB0LC1RC1RF0RD1LC1LB0RE---0LF1RA0LC Raw30OneLCZeroRERadix BB6.Agent32Raw30OneLCZeroRERadix.TripleFrame.V1 never
1RB1RA1RC---0RD1LC1LB0RE1LF1RE1RA0LF Raw30OneLCZeroREBinary BB6.Agent32Raw30OneLCZeroREBinary.V0 never
1RB1RB1RC---0RD1LC1LB0RE1LF1RE1RA0LF Raw30OneLCZeroREBinary BB6.Agent32Raw30OneLCZeroREBinary.V1 never
1RB0RF1RC---0RD1LC1LB0RE1LF1RE1RA0LF Raw30OneLCZeroREBinary BB6.Agent32Raw30OneLCZeroREBinary.V2 never
1RB1RF1RC---0RD1LC1LB0RE1LF1RE1RA0LF Raw30OneLCZeroREBinary BB6.Agent32Raw30OneLCZeroREBinary.V3 never
1RB1LF1RC0RF0RD1LC1LB0RE0LE1RA---0LD Raw30OneLCZeroRESweep BB6.Agent32Raw30OneLCZeroRESweep.Double never
1RB1LF1RC0LF0RD1LC1LB0RE---1RD1LA1RC Raw30OneLCZeroRESweep BB6.Agent32Raw30OneLCZeroRESweep.Linear never
EOF
elif [[ "$label" == OneLCOneRD ]]; then
  t=1RB0LE1RC1LE0RD1LC1LB1RD---0LF0LA0RC
  ./discover "$t" 10000 8 "$prefix-single"
  test "$(wc -l < "$prefix-single.tsv")" = 1
  cat "$prefix-single.tsv" >> "$prefix-late.tsv"
  for mod in Sweep Counter; do
    "$LEAN" -o Raw30OneLCOneRD$mod.olean Raw30OneLCOneRD$mod.lean
  done
  cat > extra-child.manifest <<'EOF'
1RB---1RC0LE0RD1LC1LB1RD0RF0LB1RF0RA Raw30OneLCOneRDSweep BB6.Agent32Raw30OneLCOneRDSweep never
1RB0RE1RC0LE0RD1LC1LB1RD0RF0LE1RA--- Raw30OneLCOneRDCounter BB6.Agent32Raw30OneLCOneRDCounter.V0 never
1RB1RE1RC0LE0RD1LC1LB1RD0RF0LE1RA--- Raw30OneLCOneRDCounter BB6.Agent32Raw30OneLCOneRDCounter.V1 never
1RB0RF1RC0LE0RD1LC1LB1RD0RF0LE1RA--- Raw30OneLCOneRDCounter BB6.Agent32Raw30OneLCOneRDCounter.V2 never
1RB1RF1RC0LE0RD1LC1LB1RD0RF0LE1RA--- Raw30OneLCOneRDCounter BB6.Agent32Raw30OneLCOneRDCounter.V3 never
1RB---1RC1LE0RD1LC1LB1RD0RE1RF1RA0LB Raw30OneLCOneRDCounter BB6.Agent32Raw30OneLCOneRDCounter.Alt never
EOF
elif [[ "$label" == OneLCOneRB ]]; then
  t=1RB1LE1RC0RE0RD1LC1LB1RB0RF0LD1RA---
  ./discover "$t" 10000 8 "$prefix-single"
  test "$(wc -l < "$prefix-single.tsv")" = 1
  cat "$prefix-single.tsv" >> "$prefix-late.tsv"
  for mod in Counter Sweep FAR; do
    "$LEAN" -o Raw30OneLCOneRB$mod.olean Raw30OneLCOneRB$mod.lean
  done
  cat > extra-child.manifest <<'EOF'
1RB0LC1RC1RE0RD1LC1LB1RB---1RF1RA0LC Raw30OneLCOneRBCounter BB6.Agent32Raw30OneLCOneRBCounter.ZeroLC never
1RB1LE1RC1RE0RD1LC1LB1RB---1RF1RA0LC Raw30OneLCOneRBCounter BB6.Agent32Raw30OneLCOneRBCounter.OneLE never
1RB0LA1RC0RE0RD1LC1LB1RB0RF0LD1RA--- Raw30OneLCOneRBSweep BB6.Agent32Raw30OneLCOneRBSweep never
1RB1LF1RC1RE0RD1LC1LB1RB1RF1RA---0LC Raw30OneLCOneRBFAR BB6.Agent32Raw30OneLCOneRBFAR never
EOF
elif [[ "$label" == OneLCZeroRB ]]; then
  for t in 1RB1RE1RC1RA0RD1LC1LB0RB---0LF1RA1LE 1RB1RE1RC1RA0RD1LC1LB0RB---0LF1LB1LE 1RB1RE1RC1RA0RD1LC1LB0RB---0LF0LC1LE; do
    ./discover "$t" 20000 8 "$prefix-single"
    test "$(wc -l < "$prefix-single.tsv")" = 1
    cat "$prefix-single.tsv" >> "$prefix-late.tsv"
  done
elif [[ "$label" == OneLCZeroRA ]]; then
  "$LEAN" -o Raw30OneLCZeroRAFAR.olean Raw30OneLCZeroRAFAR.lean
  cat > extra-child.manifest <<'EOF'
1RB1RD1RC0LE0RD1LC1LB0RA0LB1LF1LE--- Raw30OneLCZeroRAFAR BB6.Agent32Raw30OneLCZeroRAFAR never
EOF
elif [[ "$label" == OneLBZeroRA ]]; then
  "$LEAN" -o Raw30OneLBZeroRAGrowth.olean Raw30OneLBZeroRAGrowth.lean
  cat > extra-child.manifest <<'EOF'
1RB0LE1RC0RA0RD1LB1LB1RE1LA0LF1LE--- Raw30OneLBZeroRAGrowth BB6.Agent32Raw30OneLBZeroRAGrowth never
EOF
elif [[ "$label" == OneREOneLA || "$label" == OneREOneRD || "$label" == OneREOneRF || "$label" == OneREOneLD || "$label" == OneREZeroLA || "$label" == OneREOneLB || "$label" == OneREZeroRF || "$label" == OneREZeroLF || "$label" == ZeroREOneLD || "$label" == ZeroREOneLF || "$label" == ZeroREOneRD || "$label" == ZeroREOneLE || "$label" == ZeroREOneRF || "$label" == ZeroREZeroLE || "$label" == ZeroREZeroRF || "$label" == ZeroREOneLC || "$label" == ZeroREOneLA || "$label" == ZeroREZeroLD || "$label" == ZeroREZeroLF || "$label" == ZeroLAZeroLE || "$label" == ZeroLAZeroRE || "$label" == ZeroLAOneLE || "$label" == ZeroLAZeroLB || "$label" == ZeroLAOneLB || "$label" == ZeroLAOneLD || "$label" == ZeroLAOneRD || "$label" == ZeroLAOneLA || "$label" == ZeroLAOneRE || "$label" == OneLCOneLE || "$label" == OneLCOneRE || "$label" == OneLCZeroLE || "$label" == ZeroLDOneRE || "$label" == ZeroLDOneLE || "$label" == ZeroLDZeroLE || "$label" == ZeroLDOneLA || "$label" == ZeroLDOneRD || "$label" == ZeroLDZeroRE || "$label" == ZeroLDOneLB || "$label" == OneLBOneLA || "$label" == OneLBZeroLE || "$label" == OneLBOneLE || "$label" == OneLBOneRE ]]; then
  bash check_remaining_blocks.sh "$label" "$prefix"
elif [[ "$label" == OneLBZeroRE ]]; then
  python3 specialize.py 2
  sed 's/WIDTH/2/g' BlockPair.template.lean > BlockPair2.lean
  for mod in BlockMacro2 BlockFAR2 BlockFARBridge2 BlockPair2; do
    "$LEAN" -o "$mod.olean" "$mod.lean"
  done
  python3 block_pair_cert.py 1RB0RA1RC0RE0RD1LB1LB---1RA0LF1LE1LF 2 0:4:2:4 0:4:2:4 OneLBZeroREBlock
  "$LEAN" -o Raw30OneLBZeroREBlock.olean Raw30OneLBZeroREBlock.lean
  cat > extra-child.manifest <<'EOF'
1RB0RA1RC0RE0RD1LB1LB---1RA0LF1LE1LF Raw30OneLBZeroREBlock BB6.Agent32Raw30OneLBZeroREBlock never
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
python3 extend_packed.py proof 600 "$root" "$label" "$prefix" "$bound" extra-child.manifest
if [[ "$label" == OneREZeroLB ]]; then python3 fix_onere_zerolb_bounds.py proof; fi
python3 build_dag.py proof "${JOBS:-2}"
(cd proof; export LEAN_PATH=.:..:../deps; "$LEAN" -o "Raw30${label}Root.olean" "Raw30${label}Root.lean")
