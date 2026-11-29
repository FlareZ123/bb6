#!/usr/bin/env bash
# Called only by the existing manual Raw44 source dispatcher.
set -euo pipefail
MODE="$1"
CHILD="$2"
D=im-results/agent16-raw44
S=/tmp/raw44-re-source
O=/tmp/raw44-re-proof
case "$CHILD" in
  0RE) B=7107; N=350; W="$D/0LA-0RE-witnesses.json.gz";;
  1RE) B=2082; N=400; W="$D/0LA-1RE-complete-witnesses.json";;
  *) echo "Unknown child $CHILD" >&2; exit 2;;
esac
ROOT="$S/Raw44B10LAC1${CHILD}ClosedAssembled.lean"
THM="BB6.Agent16Raw44B10LAC1${CHILD}Closed.cover"
PARENT="1RB---_1RC0LA_0RD${CHILD}_1LD1LB_------_------"
case "$MODE" in
  generate)
    mkdir -p "$S"
    if [[ "$CHILD" == 1RE && ! -f "$W" ]]; then
      node "$D/regenerate_re_witnesses.cjs" 1RE
    fi
    python "$D/reproduce_b1lc.py" "$S" --b1 0LA --c1 "$CHILD" --module-nodes "$N" \
      --ngram-group-size 4 --ngram-max-bytes 70000 --witnesses "$W"
    python "$D/reshard_closed.py" --max-bytes 70000 "$S"/*Part*.lean
    cp "$W" "$S/"
    git rev-parse HEAD > "$S/source-commit.txt"
    ;;
  compile)
    mkdir -p "$O"
    python im-results/agent13-coverage/unpack.py
    printf '#!/bin/sh\nexec lean -j1 "$@"\n' > /tmp/raw44-re-lean
    chmod +x /tmp/raw44-re-lean
    timeout 85m python tools/lean_compile_closure.py --workdir "$O" --jobs 2 --lean /tmp/raw44-re-lean \
      --source-root "$S" --precompiled-manifest /tmp/raw44-core/manifest.json --precompiled-dir /tmp/raw44-core \
      --manifest "$O/manifest.json" --label "raw44-b10la-$CHILD" --theorem "$THM" --parent-table "$PARENT" \
      --weighted-bound "$B" --artifact-name "raw44-b10la-proof-$CHILD" \
      --provenance-input "$D/reproduce_b1lc.py" --provenance-input "$W" "$ROOT" 2>&1 | tee "$O/audit.log"
    python im-results/agent4-raw109/audit_axioms.py "$O/audit.log" "$THM"
    ;;
  checkpoint)
    if [[ -f "$ROOT" && -d "$O" && -x /tmp/raw44-re-lean ]]; then
      python tools/lean_compile_closure.py --manifest-only --allow-missing-objects --require-source-copy \
        --workdir "$O" --artifact-dir "$O" --lean /tmp/raw44-re-lean --source-root "$S" \
        --manifest "$O/partial-manifest.json" --label "raw44-b10la-partial-$CHILD" "$ROOT"
    fi
    ;;
  *) echo "Unknown mode $MODE" >&2; exit 2;;
esac
