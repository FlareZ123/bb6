#!/usr/bin/env bash
set -euo pipefail
: "${LEAN:=$(command -v lean)}"
node pair-run-certificate.js --json > pair-run.json
python3 emit_pair_run.py pair-run.json
for mod in MaskMap MaskBiDFA Raw30ZeroLDOneREPairRun; do
  "$LEAN" -o "$mod.olean" "$mod.lean"
done
