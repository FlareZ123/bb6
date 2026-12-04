#!/usr/bin/env bash
# Exhaustive two-hole row66 proof, using the existing certified block-pair checker.
set -euo pipefail
d="$(cd "${1:?repository root}" && pwd)"
w="$(cd "${2:?work directory}" && pwd)"
cd "$w"
export LEAN_PATH=.:deps
cp "$d"/im-results/agent13-block-far/{specialize.py,BlockMacro.lean,BlockFAR.lean,BlockFARBridge.lean,RangeCheck.lean} .
cp "$d"/im-results/agent32-raw30/{BlockPair.template.lean,block_pair_cert.py} .
lean -o SweepPumping.olean SweepPumping.lean
for width in 2 7; do
  python3 specialize.py "$width"
  sed "s/WIDTH/$width/g" BlockPair.template.lean > "BlockPair$width.lean"
  for mod in "BlockMacro$width" "BlockFAR$width" "BlockFARBridge$width" "BlockPair$width"; do
    lean -o "$mod.olean" "$mod.lean"
  done
done
for code in 0LA 0LB 0LC 0LD 0LE 0RA 0RB 0RC 0RD 0RE 1LA 1LB 1LC 1LD 1LE 1LF 1RB 1RC 1RD 1RE; do
  width=2; depth=1
  if [[ "$code" == 1LC ]]; then width=7; depth=2; fi
  label="ZeroRELDLate66D$code"
  mod="Raw30$label"
  table="1RB1LF1RC0LB0RD0RE1LB${code}1LD0RA1RE---"
  python3 block_pair_cert.py "$table" "$width" "$depth" "$depth" "$label" 1000
  lean -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.log"
  grep -F "'BB6.Agent32$mod.never' depends on axioms:" "$mod.log"
  if grep -Eq 'sorryAx|native_decide|error:' "$mod.log"; then exit 1; fi
  cp "$mod.lean" "$mod.olean" "$mod.log" accepted/
done
mod=Raw30ZeroRELDLate66Cover
node "$d/im-results/agent32-raw30/LDLateSweep.js" cover 66 "$mod.lean"
lean -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.log"
grep -F "'BB6.Agent32$mod.cover' depends on axioms:" "$mod.log"
if grep -Eq 'sorryAx|native_decide|error:' "$mod.log"; then exit 1; fi
cp "$mod.lean" "$mod.olean" "$mod.log" accepted/
# Include the exact transitive source dependencies of the generated theorems.
for mod in SweepPumping BlockMacro2 BlockFAR2 BlockFARBridge2 BlockPair2 BlockMacro7 BlockFAR7 BlockFARBridge7 BlockPair7; do
  cp "$mod.lean" "$mod.olean" accepted/
done
