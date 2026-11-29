#!/usr/bin/env bash
set -euo pipefail
D=im-results/agent16-raw44
P=/tmp/raw44-canonical38-proof
O=/tmp/raw44-canonical38-membership
mkdir -p "$O"

python im-results/agent11-raw39/unpack_raw39lb_proofs.py
python im-results/agent11-raw39/prepare_raw39la_frontier.py
python im-results/agent13-coverage/unpack.py
python - "$P" <<'PY'
import sys
from pathlib import Path
out=Path(sys.argv[1])
present=set()
for source in Path(".").rglob("*.lean"):
    if any(part in {".git",".lake","build","dist"} for part in source.parts):
        continue
    present.add(source.stem)
removed=0
for source in out.rglob("*.lean"):
    if source.stem in present:
        source.unlink()
        removed += 1
print("Removed", removed, "artifact source shadows; repository sources take precedence")
PY

printf '#!/bin/sh\nexec lean -j1 "$@"\n' > /tmp/raw44-canonical38-lean
chmod +x /tmp/raw44-canonical38-lean
python tools/lean_compile_closure.py --workdir "$O" --jobs 2 --lean /tmp/raw44-canonical38-lean \
  --override FastBiDFA=im-results/agent32-raw59/FastBiDFA.lean \
  --source-root "$P" --precompiled-manifest "$P/manifest.json" --precompiled-dir "$P" \
  --manifest "$O/manifest.json" --label raw44-canonical38-membership-probe \
  --theorem BB6.Agent16Raw44Canonical38MembershipProbe.probe \
  --artifact-name raw44-canonical38-membership-probe \
  --provenance-input "$D/Raw44Canonical38MembershipProbe.lean" \
  "$D/Raw44Canonical38MembershipProbe.lean" 2>&1 | tee "$O/audit.log"
python im-results/agent4-raw109/audit_axioms.py "$O/audit.log" \
  BB6.Agent16Raw44Canonical38MembershipProbe.probe
