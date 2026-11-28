#!/usr/bin/env bash
set -euo pipefail

ROOT="$(git rev-parse --show-toplevel)"
OUT="${1:-/tmp/canonical38-sibling-farbank}"
MAX_STATES="${2:-6}"
mkdir -p "$(dirname "$OUT")"
python3 "$ROOT/im-results/agent50-canonical38-sibling-quotient/prepare_far6.py" --out "$OUT"

g++ -std=c++20 -O3 "$ROOT/im-results/agent19-raw40-cut/farbank.cpp" -o "$OUT/farbank"
/usr/bin/time -v "$OUT/farbank" "$MAX_STATES" < "$OUT/farbank.in" > "$OUT/far$MAX_STATES.txt" 2> "$OUT/far$MAX_STATES.log"

HITS="$(wc -l < "$OUT/far$MAX_STATES.txt" | tr -d ' ')"
python3 - "$OUT" "$HITS" "$MAX_STATES" <<'PY'
import hashlib, json, pathlib, sys
out = pathlib.Path(sys.argv[1])
hits = int(sys.argv[2])
max_states = int(sys.argv[3])
manifest = json.loads((out / "manifest.json").read_text())
report = {
    "status": "candidate-search-complete",
    "method": "Agent19 farbank.cpp",
    "max_automaton_states": max_states,
    "residuals": manifest["canonical_open_children"],
    "hits": hits,
    "farbank_input_sha256": manifest["farbank_input_sha256"],
    "candidate_sha256": hashlib.sha256((out / f"far{max_states}.txt").read_bytes()).hexdigest(),
    "log_sha256": hashlib.sha256((out / f"far{max_states}.log").read_bytes()).hexdigest(),
    "manifest_sha256": hashlib.sha256((out / "manifest.json").read_bytes()).hexdigest(),
}
(out / "summary.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps(report, indent=2))
PY
cat "$OUT/far$MAX_STATES.log"
cat "$OUT/far$MAX_STATES.txt"
