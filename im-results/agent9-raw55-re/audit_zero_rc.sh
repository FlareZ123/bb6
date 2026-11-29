#!/usr/bin/env bash
set -euo pipefail
root=im-results/agent9-raw55-re
work=/tmp/a9-raw55-zero-rc
stage=${1:-1}
case "$stage" in
  1) tags=(Z0LE Z1LE Z1RE Z1RF); module=Raw55ZeroRCSubparents; ns=BB6.Agent9Raw55ZeroRC; label=raw55-zero-rc-four-subparents ;;
  2) tags=(Z0RE Z0RF Z1LA Z1LC Z1RD Z1LB); module=Raw55ZeroRCStage2; ns=BB6.Agent9Raw55ZeroRCStage2; label=raw55-zero-rc-six-subparents ;;
  *) exit 2 ;;
esac
python im-results/agent13-coverage/unpack.py
python im-results/agent25-raw55/generate.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
for tag in "${tags[@]}"; do
  python "$root/generate_siblings.py" "$tag"
done
python tools/lean_compile_closure.py --workdir "$work" --jobs 4 \
  --manifest "$work/manifest.json" --label "$label" \
  --theorem "$ns.refined" --weighted-bound 7014 \
  --artifact-name raw55-zero-rc-source-proof \
  --provenance-input "$root/zero_rc_subparents.json" \
  --provenance-input "$root/generate_siblings.py" \
  --provenance-input im-results/agent2-tnf-raw124/fast_partition.cpp \
  --provenance-input im-results/agent19-raw40-cut/farbank.cpp \
  --provenance-input im-results/agent1-ngram/ngram.cpp \
  "$root/$module.lean" 2>&1 | tee /tmp/a9-raw55-zero-rc.log
theorems=("$ns.selected_sound" "$ns.removed_count" "$ns.remaining_count" "$ns.refined")
for tag in "${tags[@]}"; do
  theorems+=("BB6.Agent9Raw55${tag}Audit.all_branch")
done
if [[ "$stage" == 2 ]]; then
  theorems+=(BB6.Agent9Raw55ZeroRCRecursion.never BB6.Agent9Raw55ZeroRCRecursion.macroReturn BB6.Agent9Raw55ZeroRCRecursion.first BB6.Agent9Raw55ZeroRCRecursion.growth)
fi
python im-results/agent4-raw109/audit_axioms.py /tmp/a9-raw55-zero-rc.log "${theorems[@]}"
cp /tmp/a9-raw55-zero-rc.log "$work/audit.log"
