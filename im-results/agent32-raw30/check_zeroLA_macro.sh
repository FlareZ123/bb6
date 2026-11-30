#!/usr/bin/env bash
set -euo pipefail
# In the prepared Raw30 workspace, with exact original BlockMacro sources.
export LEAN_PATH=.:deps
: "${LEAN:=$(command -v lean)}"
python3 specialize.py 6 9
for w in 6 9; do
  sed "s/WIDTH/$w/g" BlockPair.template.lean > "BlockPair$w.lean"
  for mod in "BlockMacro$w" "BlockFAR$w" "BlockFARBridge$w" "BlockPair$w" "Raw30OneLBZeroLAMacro$w"; do
    "$LEAN" -o "$mod.olean" "$mod.lean"
  done
done
