#!/usr/bin/env bash
# Replay in fresh workdir containing this directory's files, with compiled original dependencies.
set -euo pipefail
export LEAN_PATH=".:$(realpath "$1")"
LEAN=${LEAN:-lean}
"$LEAN" --version
check() { "$LEAN" -o "$1.olean" "$1.lean"; }
check Raw54RootOneRFChunk
check CycleJoinExact
check PaddedMacroCounter
check MacroStack
for m in SixCounter ThreeCounter Grammar Modulo RunLengthPump PairedSweep; do check "Raw54RootOneRF$m"; done
python3 cycle_chunks.py
echo 'Expected CycleA source blob: b8f59285388f5c96c36b0782dfd68b176f57afff'
test "$(git hash-object Raw54RootOneRFCycleA.lean)" = b8f59285388f5c96c36b0782dfd68b176f57afff
check Raw54RootOneRFCycleA
python3 cycle_banks.py > banks.modules
for m in $(cat banks.modules); do check "$m"; done
check Raw54RootOneRFHardTwo
