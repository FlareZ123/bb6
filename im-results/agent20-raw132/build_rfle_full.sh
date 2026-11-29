#!/usr/bin/env bash
set -euo pipefail
REPO="${GITHUB_WORKSPACE:-$PWD}"
ROOT="$REPO/im-results/agent20-raw132"
WORK="${RUNNER_TEMP:-/tmp}/raw132-pair-recover"
# Only restore previously checked modules and the exact existing candidate bank.
bash "$ROOT/recover_pair.sh" prepare-only
gh api repos/FlareZ123/bb6/actions/artifacts/15303569321/zip > "$WORK/la.zip"
python3 "$ROOT/recover_pair.py" la "$WORK/la.zip" "$WORK/la"
rm "$WORK/la.zip"
deps="$(find /tmp/raw132-deps -name Agent46CanonicalCut.olean -printf '%h\n' | head -n 1)"
packed="$(find /tmp/raw132-raw30 -name PackedCut.olean -printf '%h\n' | head -n 1)"
raw133="$(find /tmp/raw132-raw133 -name Raw133Base.olean -printf '%h\n' | head -n 1)"
test -n "$deps"; test -n "$packed"; test -n "$raw133"
BANK="$WORK/bank"
cd "$BANK"
ln -sfn "$deps" deps
ln -sfn "$packed" packed
trap 'rm -f "$BANK/deps" "$BANK/packed"' EXIT
export LEAN="$(command -v lean)"
BASE_PATH="$WORK:$WORK/lf:$WORK/lc:$WORK/la:$WORK/hard:$BANK:$deps:$packed:$raw133:$ROOT"
# Reconstruct only five missing source banks; no simulator/NGram/FAR rediscovery.
for move in 1LD 1LC 1LB 1RF 0LF; do
  case "$move" in
    1LD) prefix=Raw132RFLELD; chunk=400 ;;
    1LC) prefix=Raw132RFLELC; chunk=1200 ;;
    1LB) prefix=Raw132RFLELB; chunk=1200 ;;
    1RF) prefix=Raw132RFLERF; chunk=1200 ;;
    0LF) prefix=Raw132RFLE0LF; chunk=1200 ;;
  esac
  python3 emit_packed132.py --move "$move" --out "proof$move" --prefix "$prefix" --chunk "$chunk"
  export LEAN_PATH="$BANK/proof$move:$BASE_PATH"
  python3 build132.py "proof$move" 3 | tee "$WORK/$move-build.log"
  BASE_PATH="$BANK/proof$move:$BASE_PATH"
done
export LEAN_PATH="$BASE_PATH"
cd "$ROOT"
lean -o "$WORK/Raw132RFLEFull.olean" Raw132RFLEFull.lean 2>&1 | tee "$WORK/full-join-audit.log"
python3 - "$WORK/full-join-audit.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
for short in ("le_checked","le_residuals_empty","le_cover","rf_checked","frontier_eq",
              "frontier_length","rf_cover_of_five","root_cover_of_fourteen"):
    name="BB6.Agent20Raw132.RFLEFull."+short
    match=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
    if match:
        assert set(x.strip() for x in match[1].split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"}, name
    else:
        assert "'"+name+"' does not depend on any axioms" in log, name
assert "sorryAx" not in log
print("PASS: full RFLE Cover and exact fourteen-obligation Raw132 interface")
PY
