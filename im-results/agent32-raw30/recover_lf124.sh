#!/usr/bin/env bash
# Preserve original group allocation, theorem signatures and Core, while
# replacing open-term proof bodies in the two historically slow groups.
set -euo pipefail
w=$1
d=$2
g=$3
[[ "$g" == 1 || "$g" == 2 ]]
stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
node "$d/LF124Counter.js" "$stage/Raw30ZeroRELF124.lean" --short-open
node "$d/split_lf124.js" "$stage"
cmp "$stage/Raw30ZeroRELF124Core.lean" "$w/Raw30ZeroRELF124Core.lean"
cmp "$stage/Raw30ZeroRELF124.lean" "$w/Raw30ZeroRELF124.lean"
cp "$stage/Raw30ZeroRELF124Part$g.lean" "$w/"
node "$d/split_lf124_recovery.js" "$w" "$g" 4
