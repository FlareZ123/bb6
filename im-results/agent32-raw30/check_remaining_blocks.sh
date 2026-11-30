#!/usr/bin/env bash
# Focused original-source nonhalting certificates, then exact late closes.
set -euo pipefail
label=${1:?branch label}
prefix=${2:?prefix}
: "${LEAN:=$(command -v lean)}"
case "$label" in
  ZeroLDOneLB)
    cat > block-hard.manifest <<'EOF'
1RB---1RC1RE0RD0LD1LB1LB1RA1LF0RA0LF 3 1 1
1RB---1RC1RE0RD0LD1LB1LB1RA1LF0RE0LF 3 1 1
EOF
    late_count=0 ;;
  OneLBOneLA)
    cat > block-hard.manifest <<'EOF'
1RB0LA1RC1LA0RD1LB1LB0RE0RF0LB0LA--- 2 4 3
1RB0LA1RC1LA0RD1LB1LB0RE1RF0LB0RC--- 2 4 3
1RB0LA1RC1LA0RD1LB1LB0RE1RF0LB1RC--- 2 4 3
1RB0LA1RC1LA0RD1LB1LB0RE1RF0LF1RC--- 2 4 3
1RB0LA1RC1LA0RD1LB1LB1RE0RF0LE1RA--- 2 2 2
1RB0LA1RC1LA0RD1LB1LB1RE0RF0RB1RA--- 2 3 2
1RB0LA1RC1LA0RD1LB1LB1RE0RF1RB1RA--- 2 2 2
EOF
    late_count=12 ;;
  OneLBZeroLE)
    cat > block-hard.manifest <<'EOF'
1RB---1RC0LE0RD1LB1LB0RA1LF0LF0LB1RF 3 2 4
1RB---1RC0LE0RD1LB1LB0RE1RA0LF1RD1LF 3 3 4
1RB0RA1RC0LE0RD1LB1LB---1RA1LF1LE0LA 6 1 1
1RB0RF1RC0LE0RD1LB1LB1LE0LA0LD0RA--- 2 4 4
1RB1RE1RC0LE0RD1LB1LB---1RA1LF0RA0LF 4 1 1
1RB1RE1RC0LE0RD1LB1LB---1RA1LF0RE0LF 4 1 1
1RB1RF1RC0LE0RD1LB1LB---0RA1LE1RA1LB 2 1 1
1RB1RF1RC0LE0RD1LB1LB---0RF0LC1LE0RA 2 1 2
EOF
    late_count=8 ;;
  OneLBOneLE)
    cat > block-hard.manifest <<'EOF'
1RB0LA1RC1LE0RD1LB1LB0RD1RA1LF---0LB 6 1 1
1RB0LA1RC1LE0RD1LB1LB0RD1RA1LF---1LB 6 1 1
EOF
    "$LEAN" -o Raw30OneLBRecursiveGrowth.olean Raw30OneLBRecursiveGrowth.lean
    python3 - <<'PY'
from pathlib import Path
import re
s=Path('Raw30OneLBRecursiveGrowth.lean').read_text()
pairs=re.findall(r'namespace (L\d+)\n-- ([01LRABCDEF-]{36})\n',s)
assert len(pairs)==11 and len(set(t for _,t in pairs))==11
with open('extra-child.manifest','a') as out:
    for ns,t in pairs:
        print(t,'Raw30OneLBRecursiveGrowth','BB6.Agent32Raw30OneLBRecursiveGrowth.'+ns,'never',file=out)
PY
    late_count=1 ;;
  OneLBOneRE)
    cat > block-hard.manifest <<'EOF'
1RB---1RC1RE0RD1LB1LB1LF1RA0LD0RA0LF 3 1 1
1RB---1RC1RE0RD1LB1LB1LF1RA0LD0RB0LF 3 2 1
1RB---1RC1RE0RD1LB1LB1LF1RA0LD0RE0LF 3 1 1
1RB0LF1RC1RE0RD1LB1LB---1RA0LF0RA1LF 3 1 1
1RB0LF1RC1RE0RD1LB1LB---1RA0LF0RB1LF 3 1 1
1RB0LF1RC1RE0RD1LB1LB---1RA0LF0RE1LF 3 1 1
1RB1LB1RC1RE0RD1LB1LB---1RA0LF0RB1LF 3 1 1
1RB1LB1RC1RE0RD1LB1LB---1RA0LF0RE1LF 3 1 1
1RB1LF1RC1RE0RD1LB1LB---1RA0LA0RA0LF 3 1 1
1RB1LF1RC1RE0RD1LB1LB---1RA0LA0RE0LF 3 1 1
EOF
    late_count=1 ;;
  *) echo "unsupported label: $label" >&2; exit 1 ;;
esac
for w in $(cut -d' ' -f2 block-hard.manifest | sort -un); do
  python3 specialize.py "$w"
  sed "s/WIDTH/$w/g" BlockPair.template.lean > "BlockPair$w.lean"
  for mod in "BlockMacro$w" "BlockFAR$w" "BlockFARBridge$w" "BlockPair$w"; do
    "$LEAN" -o "$mod.olean" "$mod.lean"
  done
done
j=0
while read -r table w l r; do
  name="${label}Block$j"
  python3 block_pair_cert.py "$table" "$w" "$l" "$r" "$name"
  "$LEAN" -o "Raw30$name.olean" "Raw30$name.lean"
  echo "$table Raw30$name BB6.Agent32Raw30$name never" >> extra-child.manifest
  j=$((j+1))
done < block-hard.manifest
while read -r id table; do
  if ! grep -q "^$table " extra-child.manifest; then
    ./discover "$table" 20000 8 late-candidate
    test "$(wc -l < late-candidate.tsv)" = 1
    awk '$3 != 0 {print}' late-candidate.tsv >> "$prefix-late.tsv"
  fi
done < "$prefix.final"
test "$(wc -l < "$prefix-late.tsv")" = "$late_count"
