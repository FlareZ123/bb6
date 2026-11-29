#!/usr/bin/env bash
set -euo pipefail
MODE="$1"
CHILD="$2"
D=im-results/agent16-raw44
S=/tmp/raw44-b1-source
O=/tmp/raw44-b1-proof
case "$CHILD" in
  0RB) B=675;;
  0RD) B=245;;
  1RC) B=119;;
  *) echo "Unknown child $CHILD" >&2; exit 2;;
esac
W="$S/b1-$CHILD-complete-witnesses.json.gz"
ROOT="$S/Raw44B1${CHILD}ClosedAssembled.lean"
THM="BB6.Agent16Raw44B1${CHILD}Closed.cover"
PARENT="1RB---_1RC${CHILD}_0RD---_1LD1LB_------_------"
case "$MODE" in
  generate)
    mkdir -p "$S"
    base64 -d "$D/b1-$CHILD-complete-witnesses.json.gz.b64" > "$W"
    gzip -t "$W"
    python "$D/reproduce_b1lc.py" "$S" --b1 "$CHILD" --module-nodes 650 \
      --ngram-group-size 4 --ngram-max-bytes 70000 --witnesses "$W"
    python "$D/reshard_closed.py" --max-bytes 70000 "$S"/*Part*.lean
    cp "$D"/{Raw44BinaryCounters,Raw44BinaryCounters2,Raw44TernaryCounter,Raw44TernaryCounters}.lean "$S/"
    if [[ "$CHILD" == 0RB ]]; then
      cp "$D"/{Raw44StackCounters,Raw44B1RB5Counter,Raw44B1RB119}.lean "$S/"
    fi
    git rev-parse HEAD > "$S/source-commit.txt"
    ;;
  compile)
    mkdir -p "$O"
    python im-results/agent13-coverage/unpack.py
    printf '#!/bin/sh\nexec lean -j1 "$@"\n' > /tmp/raw44-b1-lean
    chmod +x /tmp/raw44-b1-lean
    for i in 1 2 3; do lean --version && break; sleep 10; done
    timeout 90m python tools/lean_compile_closure.py --workdir "$O" --jobs 3 --lean /tmp/raw44-b1-lean \
      --source-root "$S" --precompiled-manifest /tmp/raw44-core/manifest.json --precompiled-dir /tmp/raw44-core \
      --manifest "$O/manifest.json" --label "raw44-b1-$CHILD" --theorem "$THM" --parent-table "$PARENT" \
      --weighted-bound "$B" --artifact-name "raw44-b1-proof-$CHILD" \
      --provenance-input "$D/reproduce_b1lc.py" --provenance-input "$D/b1-$CHILD-complete-witnesses.json.gz.b64" "$ROOT" 2>&1 | tee "$O/audit.log"
    python im-results/agent4-raw109/audit_axioms.py "$O/audit.log" "$THM"
    ;;
  checkpoint)
    if [[ -f "$ROOT" && -d "$O" && -x /tmp/raw44-b1-lean ]]; then
      python tools/lean_compile_closure.py --manifest-only --allow-missing-objects --require-source-copy \
        --workdir "$O" --artifact-dir "$O" --lean /tmp/raw44-b1-lean --source-root "$S" \
        --manifest "$O/partial-manifest.json" --label "raw44-b1-partial-$CHILD" "$ROOT"
    fi
    ;;
  *) echo "Unknown mode $MODE" >&2; exit 2;;
esac
