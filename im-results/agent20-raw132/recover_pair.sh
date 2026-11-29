#!/usr/bin/env bash
set -euo pipefail
REPO="${GITHUB_WORKSPACE:-$PWD}"
ROOT="$REPO/im-results/agent20-raw132"
WORK="${RUNNER_TEMP:-/tmp}/raw132-pair-recover"
mkdir -p "$WORK"
# Reuse the exact full builds, not their failed final-wrapper execution.
gh api repos/FlareZ123/bb6/actions/artifacts/15307130898/zip > "$WORK/lf.zip"
gh api repos/FlareZ123/bb6/actions/artifacts/15303563509/zip > "$WORK/lc.zip"
python3 "$ROOT/recover_pair.py" lf "$WORK/lf.zip" "$WORK/lf"
python3 "$ROOT/recover_pair.py" lc "$WORK/lc.zip" "$WORK/lc"
rm "$WORK/lf.zip" "$WORK/lc.zip"
deps="$(find /tmp/raw132-deps -name Agent46CanonicalCut.olean -printf '%h\n' | head -n 1)"
packed="$(find /tmp/raw132-raw30 -name PackedCut.olean -printf '%h\n' | head -n 1)"
raw133="$(find /tmp/raw132-raw133 -name Raw133Base.olean -printf '%h\n' | head -n 1)"
test -n "$deps"; test -n "$packed"; test -n "$raw133"
export LEAN_PATH="$WORK:$WORK/lf:$WORK/lc:$WORK/hard:$deps:$packed:$raw133:$ROOT"
cd "$ROOT"
for name in Raw132Base Raw132FirstCut Raw132RF; do
  lean -o "$WORK/$name.olean" "$name.lean"
done
# Allow the full RFLE join to reuse this exact restored context without another scan.
if [[ "${1:-}" == "prepare-only" ]]; then
  exit 0
fi
# Exact literal table check for LC, and direct generated cover audit for LF.
lean -o "$WORK/Raw132RFLC.olean" Raw132RFLC.lean 2>&1 | tee "$WORK/lc-audit.log"
lean -o "$WORK/Raw132RFLELF.olean" Raw132RFLELF.lean 2>&1 | tee "$WORK/lf-audit.log"
lean -o "$WORK/Raw132RecoveredPair.olean" Raw132RecoveredPair.lean 2>&1 | tee "$WORK/join-audit.log"
python3 - "$WORK" <<'PY'
import pathlib,re,sys
w=pathlib.Path(sys.argv[1])
wanted={
    "lc-audit.log":["BB6.Agent20Raw132RFLC.exact_cover"],
    "lf-audit.log":["BB6.Agent20Raw132RFLELF.cover"],
    "join-audit.log":["BB6.Agent20Raw132.RecoveredPair."+n for n in
                      ("checked","frontier_length","cover_of_frontier","root_cover")]}
for file,names in wanted.items():
    log=(w/file).read_text()
    for name in names:
        match=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
        if match:
            assert set(x.strip() for x in match[1].split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"}, name
        else:
            assert "'"+name+"' does not depend on any axioms" in log, name
    assert "sorryAx" not in log
print("PASS: both exact generated covers and the refined 11-residual RF join")
PY
