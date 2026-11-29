#!/usr/bin/env bash
set -euo pipefail
root=im-results/agent9-raw55-re
work=/tmp/a9-raw55-zero-rc
python im-results/agent13-coverage/unpack.py
python im-results/agent25-raw55/generate.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
for tag in Z0LE Z1LE Z1RE Z1RF; do
  python "$root/generate_siblings.py" "$tag"
done
python tools/lean_compile_closure.py --workdir "$work" --jobs 4 \
  --manifest "$work/manifest.json" --label raw55-zero-rc-four-subparents \
  --theorem BB6.Agent9Raw55ZeroRC.refined --weighted-bound 7014 \
  --artifact-name raw55-zero-rc-source-proof \
  --provenance-input "$root/zero_rc_subparents.json" \
  --provenance-input "$root/generate_siblings.py" \
  --provenance-input im-results/agent2-tnf-raw124/fast_partition.cpp \
  --provenance-input im-results/agent19-raw40-cut/farbank.cpp \
  --provenance-input im-results/agent1-ngram/ngram.cpp \
  "$root/Raw55ZeroRCSubparents.lean" 2>&1 | tee /tmp/a9-raw55-zero-rc.log
python im-results/agent4-raw109/audit_axioms.py /tmp/a9-raw55-zero-rc.log \
  BB6.Agent9Raw55Z0LEAudit.all_branch BB6.Agent9Raw55Z1LEAudit.all_branch \
  BB6.Agent9Raw55Z1REAudit.all_branch BB6.Agent9Raw55Z1RFAudit.all_branch \
  BB6.Agent9Raw55ZeroRC.selected_sound BB6.Agent9Raw55ZeroRC.removed_count \
  BB6.Agent9Raw55ZeroRC.remaining_count BB6.Agent9Raw55ZeroRC.refined
cp /tmp/a9-raw55-zero-rc.log "$work/audit.log"
