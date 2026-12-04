#!/usr/bin/env bash
# Independent width-specialized block checks and exhaustive F-slot cover per group.
set -euo pipefail
d="$(cd "${1:?repository root}" && pwd)"
w="$(cd "${2:?work directory}" && pwd)"
group="${3:?group}"
cd "$w"
export LEAN_PATH=.:deps
cp "$d"/im-results/agent13-block-far/{specialize.py,BlockMacro.lean,BlockFAR.lean,BlockFARBridge.lean,RangeCheck.lean} .
cp "$d"/im-results/agent32-raw30/{BlockPair.template.lean,block_pair_cert.py} .
node "$d/im-results/agent32-raw30/LD69BlockCover.js" "$group" "$w"
lean -o SweepPumping.olean SweepPumping.lean
cp SweepPumping.lean SweepPumping.olean accepted/
for width in $(cut -d' ' -f2 blocks.tsv | sort -un); do
  python3 specialize.py "$width"
  sed "s/WIDTH/$width/g" BlockPair.template.lean > "BlockPair$width.lean"
  for mod in "BlockMacro$width" "BlockFAR$width" "BlockFARBridge$width" "BlockPair$width"; do
    lean -o "$mod.olean" "$mod.lean"
    cp "$mod.lean" "$mod.olean" accepted/
  done
done
while read -r table width ld rd mod n; do
  python3 block_pair_cert.py "$table" "$width" "$ld" "$rd" "${mod#Raw30}" 3000 | tee "$mod.gen.log"
  grep -F "joint states $n " "$mod.gen.log"
  lean -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.log"
  grep -F "'BB6.Agent32$mod.never' depends on axioms:" "$mod.log"
  grep -E "depends on axioms: \[(propext, )?(Classical.choice, )?Quot.sound\]" "$mod.log"
  if grep -Eq 'sorryAx|native_decide|error:' "$mod.log"; then exit 1; fi
  cp "$mod.lean" "$mod.olean" "$mod.log" "$mod.gen.log" accepted/
done < blocks.tsv
if [[ "$group" == root ]]; then
  cp Raw30ZeroRELDLate69Cover.lean accepted/
else
  mod="Raw30ZeroRELD69D${group}BlockCover"
  lean -o "$mod.olean" "$mod.lean" 2>&1 | tee "$mod.log"
  grep -F "'BB6.Agent32$mod.cover' depends on axioms:" "$mod.log"
  grep -E "depends on axioms: \[(propext, )?(Classical.choice, )?Quot.sound\]" "$mod.log"
  if grep -Eq 'sorryAx|native_decide|error:' "$mod.log"; then exit 1; fi
  cp "$mod.lean" "$mod.olean" "$mod.log" accepted/
fi
cp blocks.tsv "accepted/blocks-$group.tsv"
