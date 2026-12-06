#!/usr/bin/env bash
# Literal Bash steps extracted from the Agent13 manual coverage workflow.
# The workflow owns conditions, inputs, environments, and artifact transport.
# Each case discards the selector before running the original step body.
case "${1:-}" in
rootsibling-kernel-check-selected-rooted-frontier-refinement)
shift
set -euo pipefail
target=im-results/agent47-rooted-tnf/RootSiblingFirstHole.lean
if [ "$TARGET" = weighted-tnf-canonical-frontier ]; then
  target=im-results/agent47-rooted-tnf/CanonicalFrontier.lean
elif [ "$TARGET" = weighted-tnf-raw114-cut ]; then
  target=im-results/agent47-raw114-cut/Raw114CutData.lean
elif [ "$TARGET" = weighted-tnf-raw47-cut ]; then
  target=im-results/agent19-d1-pilot/Raw47Agent31Graft.lean
elif [ "$TARGET" = weighted-tnf-raw55-cut ]; then
  target=im-results/agent25-raw55/Raw55Canonical64Graft.lean
elif [ "$TARGET" = weighted-tnf-raw55-progress ]; then
  target=im-results/agent25-raw55/Raw55Progress.lean
elif [ "$TARGET" = weighted-tnf-raw55-sibling-progress ]; then
  target=im-results/agent9-raw55-re/Raw55SiblingProgressAccepted.lean
elif [ "$TARGET" = weighted-tnf-raw49-progress ]; then
  target=im-results/agent7-raw49/Raw49Progress97.lean
elif [ "$TARGET" = weighted-tnf-raw47-far5 ]; then
  target=im-results/agent19-d1-pilot/Raw47Far5Agent31Graft.lean
elif [ "$TARGET" = weighted-tnf-raw47-depth3-far6 ]; then
  target=im-results/agent50-raw47-depth3/Raw47Depth3Cut.lean
fi
if [ "$TARGET" = weighted-tnf-raw55-sibling-progress ]; then
  # Add 0RB/0RD/0RF plus the ten source-accepted E1=0RC subparent Covers;
  # source-check the local 199-residual Raw55 parent refinement independently
  # of the global Canonical37 package.
  python im-results/agent9-raw55-re/generate_siblings.py RB
  python im-results/agent9-raw55-re/generate_siblings.py RF
  python im-results/agent25-raw55/generate_rd.py
  for tag in Z0LE Z1LE Z1RE Z1RF Z0RE Z0RF Z1LA Z1LC Z1RD Z1LB; do
    python im-results/agent9-raw55-re/generate_siblings.py "$tag"
  done
  precompiled=()
  if [ -s /tmp/raw55-precompiled/manifest.json ]; then
    precompiled=(--precompiled-manifest /tmp/raw55-precompiled/manifest.json --precompiled-dir /tmp/raw55-precompiled)
  fi
  python tools/lean_compile_closure.py "${precompiled[@]}" \
    --source-root im-results/agent9-raw55-re/generated-ra \
    --source-root im-results/agent9-raw55-re/generated-re \
    --source-root im-results/agent9-raw55-re/generated-lc \
    --source-root im-results/agent9-raw55-re/generated-rd1 \
    --source-root im-results/agent9-raw55-re/generated-rb \
    --source-root im-results/agent9-raw55-re/generated-rf \
    --source-root im-results/agent9-raw55-re/generated-z0le \
    --source-root im-results/agent9-raw55-re/generated-z1le \
    --source-root im-results/agent9-raw55-re/generated-z1re \
    --source-root im-results/agent9-raw55-re/generated-z1rf \
    --source-root im-results/agent9-raw55-re/generated-z0re \
    --source-root im-results/agent9-raw55-re/generated-z0rf \
    --source-root im-results/agent9-raw55-re/generated-z1la \
    --source-root im-results/agent9-raw55-re/generated-z1lc \
    --source-root im-results/agent9-raw55-re/generated-z1rd \
    --source-root im-results/agent9-raw55-re/generated-z1lb \
    --source-root im-results/agent25-raw55/generated-rd \
    --override FastBiDFA=im-results/agent32-raw59/FastBiDFA.lean \
    --provenance-input im-results/agent9-raw55-re/generate_siblings.py \
    --provenance-input im-results/agent9-raw55-re/siblings.json \
    --provenance-input im-results/agent9-raw55-re/zero_rc_subparents.json \
    --provenance-input im-results/agent9-raw55-re/Raw55ZeroRCSubparents.lean \
    --provenance-input im-results/agent9-raw55-re/Raw55ZeroRCStage2.lean \
    --provenance-input im-results/agent9-raw55-re/Raw55ZeroRCRecursion.lean \
    --provenance-input im-results/agent25-raw55/generate_rd.py \
    --provenance-input im-results/agent25-raw55/Raw55RDGrowth.lean \
    --provenance-input im-results/agent25-raw55/rb_candidate.json \
    --provenance-input im-results/agent25-raw55/exact_label_quotient.cjs --provenance-input im-results/agent25-raw55/replay_bidfa.js \
    --provenance-input im-results/agent25-raw43/discover_abstract.js \
    --provenance-input im-results/agent32-raw59/emit_rungram.py \
    --provenance-input im-results/agent32-raw59/FastBiDFA.lean \
    --provenance-input im-results/agent2-tnf-raw124/fast_partition.cpp \
    --provenance-input im-results/agent19-raw40-cut/farbank.cpp \
    --provenance-input im-results/agent31-three-hole-tnf/generate_sweeps.py \
    --provenance-input im-results/agent31-three-hole-tnf/generate_four_hole.py \
    --provenance-input im-results/agent25-raw55/generate.py \
    --provenance-input im-results/agent25-raw55/Raw55-cut.json \
    --provenance-input im-results/agent25-raw55/Raw55-open.txt \
    --workdir /tmp/a47-rootsibling --jobs 2 "$target" \
    im-results/agent25-raw55/Raw55ParentRefinementRBRDRFZ0RC.lean | tee /tmp/a47-rootsibling.log
elif [ "$TARGET" = weighted-tnf-raw49-progress ]; then
  python tools/lean_compile_closure.py \
    --source-root /tmp/raw49-generated/child0 \
    --source-root /tmp/raw49-generated/child1 \
    --source-root /tmp/raw49-generated/child7 \
    --source-root /tmp/raw49-generated/child2 \
    --source-root /tmp/raw49-generated/child5 \
    --source-root /tmp/raw49-generated/child6 \
    --source-root /tmp/raw49-generated/child3 \
    --source-root /tmp/raw49-generated/child4 \
    --source-root /tmp/raw49-generated/child8 \
    --source-root /tmp/raw49-generated/child9 \
    --source-root /tmp/raw49-generated/child10 \
    --source-root /tmp/raw49-generated/child11 \
    --source-root /tmp/raw49-generated/child12 \
    --source-root /tmp/raw49-generated/child13 \
    --source-root /tmp/raw49-generated/child14 \
    --source-root /tmp/raw49-generated/child16 \
    --source-root /tmp/raw49-generated/child17 \
    --source-root /tmp/raw49-generated/child18 \
    --source-root /tmp/raw49-generated/child19 \
    --source-root /tmp/raw49-generated/child20 \
    --source-root /tmp/raw49-generated/child21 \
    --source-root /tmp/raw49-generated/child22 \
    --source-root /tmp/raw49-generated/child24 \
    --source-root /tmp/raw49-generated/child25 \
    --workdir /tmp/a47-rootsibling --jobs 4 "$target" | tee /tmp/a47-rootsibling.log
else
  python tools/lean_compile_closure.py --workdir /tmp/a47-rootsibling --jobs 4 "$target" | tee /tmp/a47-rootsibling.log
fi
if grep -Eq 'sorryAx|native_decide' /tmp/a47-rootsibling.log; then
  echo "Forbidden proof placeholder or native_decide found in root-sibling witness closure" >&2
  exit 1
fi
if [ "$TARGET" = weighted-tnf-raw49-progress ]; then
  python3 - /tmp/a47-rootsibling.log <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = [
    "BB6.Agent7Raw49Sweep.never",
    "BB6.Agent7Raw49Cut.parent_cut",
    "BB6.Agent7.Raw49C0.all_quotient",
    "BB6.Agent7.Raw49C2.all_quotient",
    "BB6.Agent7.Raw49C5.all_quotient",
    "BB6.Agent7Raw49Progress.refined",
    "BB6.Agent7Raw49Progress.residual_count",
    "BB6.Agent7Raw49SixSweeps.Alternating.never",
    "BB6.Agent7Raw49SixSweeps.EDouble.never",
    "BB6.Agent7Raw49SixSweeps.Ones.never",
    "BB6.Agent7.Raw49C3.all_quotient",
    "BB6.Agent7.Raw49C4.all_quotient",
    "BB6.Agent7.Raw49C8.all_quotient",
    "BB6.Agent7Raw49Progress115.refined",
    "BB6.Agent7Raw49Progress115.residual_count",
    "BB6.Agent7Raw49Doubling.never",
    "BB6.Agent7Raw49C1Guard.never",
    "BB6.Agent7.Raw49C1.all_quotient",
    "BB6.Agent7.Raw49C7.all_quotient",
    "BB6.Agent7Raw49Progress113.refined",
    "BB6.Agent7Raw49Progress113.residual_count",
    "BB6.Agent7Raw49C6Counters.M600.never",
    "BB6.Agent7Raw49C6Counters.M608.never",
    "BB6.Agent7Raw49C6Counters.M613.never",
    "BB6.Agent7.Raw49C6.all_quotient",
    "BB6.Agent7Raw49Progress112.refined",
    "BB6.Agent7Raw49Progress112.residual_count",
    "BB6.Agent7.Raw49C9.all_quotient",
    "BB6.Agent7.Raw49C10.all_quotient",
    "BB6.Agent7.Raw49C11.all_quotient",
    "BB6.Agent7.Raw49C12.all_quotient",
    "BB6.Agent7.Raw49C13.all_quotient",
    "BB6.Agent7.Raw49C14.all_quotient",
    "BB6.Agent7.Raw49C16.all_quotient",
    "BB6.Agent7.Raw49C17.all_quotient",
    "BB6.Agent7.Raw49C18.all_quotient",
    "BB6.Agent7.Raw49C19.all_quotient",
    "BB6.Agent7.Raw49C20.all_quotient",
    "BB6.Agent7.Raw49C21.all_quotient",
    "BB6.Agent7.Raw49C22.all_quotient",
    "BB6.Agent7.Raw49C24.all_quotient",
    "BB6.Agent7.Raw49C25.all_quotient",
    "BB6.Agent7Raw49Progress106.refined",
    "BB6.Agent7Raw49Progress106.residual_count",
    "BB6.Agent7Raw49Progress97.refined",
    "BB6.Agent7Raw49Progress97.residual_count",
]
for name in names:
    m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
    if not m:
        raise SystemExit("missing axiom audit: " + name)
    used = {x.strip() for x in m.group(1).split(",") if x.strip()}
    if not used <= allowed:
        raise SystemExit(f"nonstandard axioms: {name}: {used-allowed}")
    print(f"{name}: {sorted(used)}")
PY
elif [ "$TARGET" = weighted-tnf-raw55-progress ]; then
  python im-results/agent4-raw109/audit_axioms.py /tmp/a47-rootsibling.log \
    BB6.Agent25Raw55Sweep.first \
    BB6.Agent25Raw55Sweep.finish \
    BB6.Agent25Raw55Sweep.growth \
    BB6.Agent25Raw55Sweep.never \
    BB6.Agent25Raw55Progress.remaining_count \
    BB6.Agent25Raw55Progress.refined
elif [ "$TARGET" = weighted-tnf-raw55-sibling-progress ]; then
  python im-results/agent4-raw109/audit_axioms.py /tmp/a47-rootsibling.log \
    BB6.Agent25Raw55Progress.remaining_count \
    BB6.Agent25Raw55Progress.refined \
    BB6.Agent9Raw55RAAudit.all_branch \
    BB6.Agent9Raw55REAudit.all_re \
    BB6.Agent9Raw55LCAudit.all_branch \
    BB6.Agent9Raw55RD1Audit.all_branch \
    BB6.Agent9Raw55SiblingProgressAccepted.remaining_count \
    BB6.Agent9Raw55SiblingProgressAccepted.ra_branch_match_count \
    BB6.Agent9Raw55SiblingProgressAccepted.re_branch_match_count \
    BB6.Agent9Raw55SiblingProgressAccepted.lc_branch_match_count \
    BB6.Agent9Raw55SiblingProgressAccepted.rd1_branch_match_count \
    BB6.Agent9Raw55SiblingProgressAccepted.sibling_removed_count \
    BB6.Agent9Raw55SiblingProgressAccepted.raw55_parent_hole_count \
    BB6.Agent9Raw55SiblingProgressAccepted.filter_partition_length \
    BB6.Agent9Raw55SiblingProgressAccepted.all_sweep_kinds_five_hole \
    BB6.Agent9Raw55SiblingProgressAccepted.all_cut_residuals_five_hole \
    BB6.Agent9Raw55SiblingProgressAccepted.sweep_removed_count \
    BB6.Agent9Raw55SiblingProgressAccepted.all_progress_residuals_five_hole \
    BB6.Agent9Raw55SiblingProgressAccepted.progress_residual_holes \
    BB6.Agent9Raw55SiblingProgressAccepted.all_residuals_five_hole \
    BB6.Agent9Raw55SiblingProgressAccepted.residual_holes \
    BB6.Agent9Raw55SiblingProgressAccepted.raw55_parent_completion_mass \
    BB6.Agent9Raw55SiblingProgressAccepted.residual_completion_mass \
    BB6.Agent9Raw55SiblingProgressAccepted.raBound \
    BB6.Agent9Raw55SiblingProgressAccepted.reBound \
    BB6.Agent9Raw55SiblingProgressAccepted.lcBound \
    BB6.Agent9Raw55SiblingProgressAccepted.rd1Bound \
    BB6.Agent9Raw55SiblingProgressAccepted.extendsTable_sound \
    BB6.Agent9Raw55SiblingProgressAccepted.siblingMatch_sound \
    BB6.Agent9Raw55SiblingProgressAccepted.refined \
    BB6.Agent9Raw55SiblingProgressAccepted.residual_mass_identity \
    BB6.Agent9Raw55RBAudit.all_branch \
    BB6.Agent9Raw55RFAudit.all_branch \
    BB6.Agent25Raw55RD.all_rd \
    BB6.Agent25Raw55ParentRefinementRBRDRF.rb_branch_match_count \
    BB6.Agent25Raw55ParentRefinementRBRDRF.rd_branch_match_count \
    BB6.Agent25Raw55ParentRefinementRBRDRF.rf_branch_match_count \
    BB6.Agent25Raw55ParentRefinementRBRDRF.sibling_removed_count \
    BB6.Agent25Raw55ParentRefinementRBRDRF.remaining_count \
    BB6.Agent25Raw55ParentRefinementRBRDRF.all_residuals_five_hole \
    BB6.Agent25Raw55ParentRefinementRBRDRF.residual_mass_identity \
    BB6.Agent25Raw55ParentRefinementRBRDRF.rbBound \
    BB6.Agent25Raw55ParentRefinementRBRDRF.rdBound \
    BB6.Agent25Raw55ParentRefinementRBRDRF.rfBound \
    BB6.Agent25Raw55ParentRefinementRBRDRF.siblingMatch_sound \
    BB6.Agent25Raw55ParentRefinementRBRDRF.refined \
    BB6.Agent25Raw55ParentRefinementRBRDRF.raw55_completion_mass_delta \
    BB6.Agent9Raw55ZeroRC.selected_sound \
    BB6.Agent9Raw55ZeroRC.removed_count \
    BB6.Agent9Raw55ZeroRC.remaining_count \
    BB6.Agent9Raw55ZeroRC.refined \
    BB6.Agent9Raw55ZeroRCStage2.selected_sound \
    BB6.Agent9Raw55ZeroRCStage2.removed_count \
    BB6.Agent9Raw55ZeroRCStage2.remaining_count \
    BB6.Agent9Raw55ZeroRCStage2.refined \
    BB6.Agent9Raw55ZeroRCRecursion.never \
    BB6.Agent9Raw55ZeroRCRecursion.macroReturn \
    BB6.Agent9Raw55ZeroRCRecursion.first \
    BB6.Agent9Raw55ZeroRCRecursion.growth \
    BB6.Agent9Raw55Z0LEAudit.all_branch \
    BB6.Agent9Raw55Z1LEAudit.all_branch \
    BB6.Agent9Raw55Z1REAudit.all_branch \
    BB6.Agent9Raw55Z1RFAudit.all_branch \
    BB6.Agent9Raw55Z0REAudit.all_branch \
    BB6.Agent9Raw55Z0RFAudit.all_branch \
    BB6.Agent9Raw55Z1LAAudit.all_branch \
    BB6.Agent9Raw55Z1LCAudit.all_branch \
    BB6.Agent9Raw55Z1RDAudit.all_branch \
    BB6.Agent9Raw55Z1LBAudit.all_branch \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.stage1_match_count \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.stage2_match_count \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.zeroRC_removed_count \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.remaining_count \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.all_residuals_five_hole \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.residual_mass_identity \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.zeroRCMatch_sound \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.refined \
    BB6.Agent25Raw55ParentRefinementRBRDRFZ0RC.raw55_completion_mass_delta
elif [ "$TARGET" = weighted-tnf-raw47-depth3-far6 ]; then
  python im-results/agent4-raw109/audit_axioms.py /tmp/a47-rootsibling.log \
    BB6.Agent50Raw47Depth3Cut.canonical_checked \
    BB6.Agent50Raw47Depth3Cut.canonical_checked_84 \
    BB6.Agent50Raw47Depth3Cut.canonical_count \
    BB6.Agent50Raw47Depth3Cut.canonical_local_sound_84
fi
;;
check-check-exact-raw10-parent-membership-in-canonical58-roster)
shift
set -euo pipefail
BASE59=$(find /tmp/canonical59-base -name selected-integration.json -printf '%h\n' | head -n1)
test -f "$BASE59/selected-integration.json"
test -f "$BASE59/generated/CanonicalSelectedParentIntegrated.lean"
test -f "$BASE59/linked/CanonicalSelectedParentIntegrated.olean"
test -f "$BASE59/linked/Canonical68StableBatch.olean"
test -f "$BASE59/linked/TNFPilot.olean"
test -f "$BASE59/linked/BB6Coverage.olean"
test -f "$BASE59/reachable-link-audit.json"
test -f "$BASE59/selected-link-audit.json"
git fetch --no-tags --depth=1 origin bd64e66c5461f413150d62b6593aa9d071de85d4
for source in im-results/agent50-weighted-tnf-pilot/TNFPilot.lean im-results/agent31-shared-core/Canonical68StableBatch.lean; do
  test "$(git rev-parse bd64e66c5461f413150d62b6593aa9d071de85d4:$source)" = "$(git rev-parse HEAD:$source)"
done
mkdir -p /tmp/a49-raw10-canonical58-membership
python - "$BASE59" <<'PY'
import hashlib, json, pathlib, sys
base59 = pathlib.Path(sys.argv[1])
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
selected = json.loads((base59 / "selected-integration.json").read_text())
assert selected["source_revision"] == "bd64e66c5461f413150d62b6593aa9d071de85d4", selected["source_revision"]
assert selected["remaining_residual_count"] == 59, selected["remaining_residual_count"]
assert selected["raw59_retained"] is True
assert {x["label"] for x in selected["accepted"]} == {"raw119", "raw115", "raw58", "raw108", "raw118"}
assert sha(base59 / "generated/CanonicalSelectedParentIntegrated.lean") == selected["source_sha256"]
assert sha(base59 / "linked/CanonicalSelectedParentIntegrated.olean") == selected["olean_sha256"]
assert sha(base59 / "reachable-link-audit.json") == selected["base_link_audit_sha256"]
assert sha(base59 / "selected-link-audit.json") == selected["selected_link_audit_sha256"]
raw10_source = pathlib.Path("im-results/agent13-cross-route-pilot/RootRaw10Core.lean").read_text()
p10_expr = "BB6Coverage.refine BB6.Agent50TNFPilot.root\n    (⟨1, by decide⟩, false)\n    (some ⟨true, false, ⟨2, by decide⟩⟩)"
assert p10_expr in raw10_source, "B0=1LC source expression changed"
p113_source = pathlib.Path("im-results/agent31-shared-core/Canonical59Raw113Membership.lean").read_text()
e1base_expr = "abbrev e1Base : PartialMachine := (pathEnd root 2 (path.take 4)).1"
p113_expr = "refine e1Base (4,true) (some ⟨true,true,2⟩)"
assert e1base_expr in p113_source and p113_expr in p113_source, "p113 source expression changed"
graft_source = pathlib.Path("im-results/agent31-shared-core/Canonical58Raw113Graft.lean").read_text()
assert "removeParents [p113] BB6.Agent32CanonicalSelectedIntegrated.rosterSelected" in graft_source
stable_source = pathlib.Path("im-results/agent31-shared-core/Canonical68StableBatch.lean").read_text()
assert "def removeParents" in stable_source and "sameTable e.2" in stable_source
report = {
    "status": "source-pinned Canonical59→58 membership proof input verified",
    "canonical59_run_id": 45880290680,
    "canonical59_artifact_id": 15147189928,
    "canonical59_artifact_sha256": "f19b9977f3e3f3a60c49ae61ad4c5a717689980191bf7ee0d23e7eeff1c27abc",
    "canonical59_source_revision": selected["source_revision"],
    "canonical59_accepted_parents": sorted(x["label"] for x in selected["accepted"]),
    "canonical59_remaining": selected["remaining_residual_count"],
    "canonical59_raw59_retained": selected["raw59_retained"],
    "canonical59_selected_source_sha256": selected["source_sha256"],
    "canonical59_selected_olean_sha256": selected["olean_sha256"],
    "canonical59_base_link_audit_sha256": selected["base_link_audit_sha256"],
    "canonical59_selected_link_audit_sha256": selected["selected_link_audit_sha256"],
    "raw10_parent_source": "im-results/agent13-cross-route-pilot/RootRaw10Core.lean",
    "raw10_parent_source_sha256": sha(pathlib.Path("im-results/agent13-cross-route-pilot/RootRaw10Core.lean")),
    "p113_source_sha256": sha(pathlib.Path("im-results/agent31-shared-core/Canonical59Raw113Membership.lean")),
    "canonical58_graft_source_sha256": sha(pathlib.Path("im-results/agent31-shared-core/Canonical58Raw113Graft.lean")),
    "stable_batch_source_sha256": sha(pathlib.Path("im-results/agent31-shared-core/Canonical68StableBatch.lean")),
    "tnfpilot_git_blob": "fa6224c77548c91818b9987beaf3f0c9c3c87b75",
    "stable_batch_git_blob": "5fd481dd94ffec245b879f7ae25352a4be36b008",
}
pathlib.Path("/tmp/a49-raw10-canonical58-membership/membership-inputs.json").write_text(
    json.dumps(report, indent=2, sort_keys=True) + "\n"
)
PY
export LEAN_PATH="$BASE59/linked"
lean --version
lean -o /tmp/a49-raw10-canonical58-membership/Raw10Canonical58MembershipProbe.olean \
  im-results/agent49-raw10-refined-cut/Raw10Canonical58MembershipProbe.lean | tee /tmp/a49-raw10-canonical58-membership.log
for theorem in \
  BB6.Agent49Raw10Canonical58MembershipProbe.count59 \
  BB6.Agent49Raw10Canonical58MembershipProbe.p113_count59 \
  BB6.Agent49Raw10Canonical58MembershipProbe.count58 \
  BB6.Agent49Raw10Canonical58MembershipProbe.p10_root \
  BB6.Agent49Raw10Canonical58MembershipProbe.p10_count59 \
  BB6.Agent49Raw10Canonical58MembershipProbe.p10_not_removed \
  BB6.Agent49Raw10Canonical58MembershipProbe.p10_count58; do
  python im-results/agent4-raw109/audit_axioms.py /tmp/a49-raw10-canonical58-membership.log "$theorem"
done
if grep -Eq 'sorryAx|native_decide' /tmp/a49-raw10-canonical58-membership.log; then exit 1; fi
python - <<'PY'
import hashlib, json, pathlib
d = pathlib.Path("/tmp/a49-raw10-canonical58-membership")
report = json.loads((d / "membership-inputs.json").read_text())
report.update({
    "status": "kernel-checked exact membership in the accepted Canonical58 roster",
    "probe_source_sha256": hashlib.sha256(pathlib.Path("im-results/agent49-raw10-refined-cut/Raw10Canonical58MembershipProbe.lean").read_bytes()).hexdigest(),
    "probe_olean_sha256": hashlib.sha256((d / "Raw10Canonical58MembershipProbe.olean").read_bytes()).hexdigest(),
    "probe_log_sha256": hashlib.sha256(pathlib.Path("/tmp/a49-raw10-canonical58-membership.log").read_bytes()).hexdigest(),
    "lean_version": "Lean 4.36.0-rc2",
    "theorems": [
        "BB6.Agent49Raw10Canonical58MembershipProbe.count59",
        "BB6.Agent49Raw10Canonical58MembershipProbe.p113_count59",
        "BB6.Agent49Raw10Canonical58MembershipProbe.count58",
        "BB6.Agent49Raw10Canonical58MembershipProbe.p10_root",
        "BB6.Agent49Raw10Canonical58MembershipProbe.p10_count59",
        "BB6.Agent49Raw10Canonical58MembershipProbe.p10_not_removed",
        "BB6.Agent49Raw10Canonical58MembershipProbe.p10_count58",
    ],
    "membership_result": "p10_count58 = 1",
})
(d / "membership-report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
PY
;;
raw10-box18to24-canonical76-compile-the-34-box-parent-cover-and-canonical76-consumer)
shift
set -euo pipefail
mkdir -p /tmp/a13-raw10-34box
W="$PWD/.tmp/a13-raw10-34box-source"
python tools/lean_compile_closure.py \
  im-results/agent13-cross-route-pilot/Root109Membership.lean \
  im-results/agent13-block-far/HeldBlockConsumer.lean \
  im-results/agent17-raw10-box-far-search/Raw10BoxCombinedConsumer.lean \
  im-results/agent13-cross-route-pilot/Canonical77HeldMembership.lean \
  im-results/agent13-block-far/HeldBlockRaw10Combined.lean \
  "$W/Box18to24Source.lean" \
  im-results/agent49-raw10-box18-24/Raw10Box18to24CombinedBridge.lean \
  im-results/agent50-weighted-tnf-pilot/Canonical76Raw10Membership.lean \
  im-results/agent31-shared-core/CanonicalTwoParentRosterOnly.lean \
  im-results/agent13-block-far/Canonical76Raw10Boxes18to24Consumer.lean \
  --workdir /tmp/a13-raw10-34box \
  --jobs 4 \
  --source-root "$W" \
  --source-root im-results/agent11-raw107 \
  --source-root im-results/agent1-raw107 \
  --source-root im-results/agent10-tnf-multipump \
  --source-root im-results/agent47-raw114-cut \
  --source-root im-results/agent47-rooted-tnf \
  --source-root im-results/agent8-counted-reset \
  --source-root im-results/agent41-m0-n16r7 \
  --source-root im-results/agent48-counted-inc0 \
  --source-root im-results/agent42-champion-terminal \
  --override TerminalBridge=im-results/agent42-champion-terminal/TerminalBridge.lean \
  --override Frontier=im-results/agent8-coverage-contract/Frontier.lean \
  --override Symmetry=im-results/agent8-coverage-contract/Symmetry.lean \
  --override RootShift=im-results/agent8-coverage-contract/RootShift.lean \
  --override OuterLCIncPrelude=im-results/agent8-counted-reset/OuterLCIncPrelude.lean \
  --override M0OddResidueSeven=im-results/agent41-m0-n16r7/M0OddResidueSeven.lean \
  --override M0EvenEightValuationEncoding=im-results/agent48-counted-inc0/M0EvenEightValuationEncoding.lean \
  --override M2EvenResidueTwo=im-results/agent42-champion-terminal/M2EvenResidueTwo.lean \
  --override Raw114CompleteData=im-results/agent47-raw114-cut/Raw114CompleteData.lean \
  --precompiled-manifest /tmp/a31-base/manifest/combined-canonical77-raw107-manifest.json \
  --precompiled-dir /tmp/a31-base \
  --manifest /tmp/a13-raw10-34box/manifest.json \
  --label raw10-34box-canonical76-consumer \
  --theorem BB6.Agent13Canonical76Raw10Boxes18to24Consumer.exact_at_champion_score \
  --artifact-name raw10-34box-canonical76-consumer-certified \
  --provenance-input im-results/agent13-block-far/Canonical76Raw10Boxes18to24Consumer.lean \
  --provenance-input im-results/agent49-raw10-box18-24/Raw10Box18to24CombinedBridge.lean \
  --provenance-input im-results/agent49-raw10-box18-24/source.tar.xz \
  --provenance-input im-results/agent49-raw10-box18-24/README.md \
  --provenance-input im-results/agent13-block-far/HeldBlockRaw10Combined.lean \
  --provenance-input im-results/agent50-weighted-tnf-pilot/Canonical76Raw10Membership.lean \
  --provenance-input im-results/agent31-shared-core/CanonicalTwoParentRosterOnly.lean \
  --provenance-input im-results/agent47-raw114-cut/generate_complete.py \
  --provenance-input im-results/agent47-raw114-cut/paired_counter.py \
  --provenance-input im-results/agent47-raw114-cut/long_sweep.py \
  --provenance-input im-results/agent8-counted-reset/OuterLCIncPrelude.lean \
  --provenance-input im-results/agent41-m0-n16r7/M0OddResidueSeven.lean \
  --provenance-input im-results/agent48-counted-inc0/M0EvenEightValuationEncoding.lean \
  --provenance-input im-results/agent42-champion-terminal/M2EvenResidueTwo.lean \
  --provenance-input /tmp/a31-base/manifest/canonical77-base-manifest.json \
  --provenance-input /tmp/a31-base/manifest/raw107-shared-manifest.json \
  --provenance-input /tmp/a31-base/manifest/combined-canonical77-raw107-manifest.json \
  --provenance-input tools/lean_compile_closure.py \
  2>&1 | tee /tmp/a13-raw10-34box.log
if grep -Eq 'sorryAx|native_decide' /tmp/a13-raw10-34box.log; then
  echo "Forbidden proof placeholder or native_decide in raw10 34-box consumer" >&2
  exit 1
fi
python3 - /tmp/a13-raw10-34box.log <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
profiles = {
    name: {x.strip() for x in axioms.split(",") if x.strip()}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
}
for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
    profiles[name] = set()
required = (
    "BB6.Agent49Box18to24CombinedBridge.open_remainder_count",
    "BB6.Agent49Box18to24CombinedBridge.raw10_cover_with_cycle_halt_boxes18to24",
    "BB6.Agent13HeldBlockRaw10Combined.raw10_cover_with_cycle_and_halt",
    "BB6.Agent31CanonicalTwoParentRosterOnly.roster76_sound",
    "BB6.Agent31CanonicalTwoParentRosterOnly.exact_at_target",
    "BB6.Agent13Canonical76Raw10Boxes18to24Consumer.exact_at_champion_score",
)
for name in required:
    if name not in profiles:
        raise SystemExit("missing axiom profile: " + name)
    bad = profiles[name] - allowed
    if bad:
        raise SystemExit(f"{name}: unexpected axioms {sorted(bad)}")
    print(f"{name}: {sorted(profiles[name])}")
print("ACCEPTED: seven rectangles at bound 598 are consumed; 34 raw10 boxes and 75 other canonical76 Covers remain explicit.")
PY
python3 - <<'PY'
import json, pathlib, os
summary = {
    "theorem": "BB6.Agent13Canonical76Raw10Boxes18to24Consumer.exact_at_champion_score",
    "status": "conditional",
    "canonical_residual_count": 76,
    "raw10_parent": "B0=1LC",
    "source_certified_rectangles": [19,18,17,8,6,3,2],
    "source_certified_rectangle_bound": 598,
    "remaining_raw10_boxes": 34,
    "remaining_other_canonical_covers": 75,
    "shared_core_run_id": 45647053824,
    "source_audit_run_id": int(os.environ["GITHUB_RUN_ID"]),
    "claim": "ExactBB6 at the champion score follows if the 34 false-match raw10 boxes and the other 75 canonical76 representatives have their stated weighted Covers."
}
pathlib.Path("/tmp/a13-raw10-34box/summary.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
print(json.dumps(summary,indent=2))
PY
;;
raw120-unpack-and-check-the-selected-raw120-certificate)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
target=im-results/agent3-tnf-raw120/Raw120Late.lean
if [ "$TARGET" = weighted-tnf-raw120-1341 ]; then
  python im-results/agent13-raw120-late1341/generate.py
  python im-results/agent13-raw120-late1341/generate_fast.py
  target=im-results/agent13-raw120-late1341/Raw120Late1341.lean
elif [ "$TARGET" = weighted-tnf-raw120-cycles ]; then
  target=im-results/agent3-tnf-raw120/Raw120EasyCycles.lean
elif [ "$TARGET" = weighted-tnf-raw120-rf ]; then
  python im-results/agent3-tnf-raw120/generate.py
  target=im-results/agent3-tnf-raw120/rf/Raw120RFData.lean
elif [ "$TARGET" = weighted-tnf-raw120-rb ]; then
  python im-results/agent3-tnf-raw120/generate_rb.py
  target=im-results/agent3-tnf-raw120/rb/Raw120RBData.lean
elif [ "$TARGET" = weighted-tnf-raw120-rc ]; then
  python im-results/agent3-tnf-raw120/generate_rc.py
  target=im-results/agent3-tnf-raw120/rc/Raw120RCData.lean
elif [ "$TARGET" = weighted-tnf-raw120-1rb ]; then
  python im-results/agent3-tnf-raw120/generate_sibling.py 1RB
  target=im-results/agent3-tnf-raw120/1rb/Raw120OneRBData.lean
elif [ "$TARGET" = weighted-tnf-raw120-1rc ]; then
  python im-results/agent3-tnf-raw120/generate_sibling.py 1RC
  target=im-results/agent3-tnf-raw120/1rc/Raw120OneRCData.lean
elif [ "$TARGET" = weighted-tnf-raw120-1rf ]; then
  python im-results/agent3-tnf-raw120/generate_sibling.py 1RF
  target=im-results/agent3-tnf-raw120/1rf/Raw120OneRFData.lean
elif [ "$TARGET" = weighted-tnf-raw120-1ra ]; then
  python im-results/agent3-tnf-raw120/generate_sibling.py 1RA
  target=im-results/agent3-tnf-raw120/1ra/Raw120OneRAData.lean
elif [ "$TARGET" = weighted-tnf-raw120-1lb ]; then
  python im-results/agent13-raw120-late1341/generate.py
  python im-results/agent13-raw120-late1341/generate_fast.py
  python im-results/agent1-bidfa-sat/emit_raw120.py > im-results/agent1-bidfa-sat/Raw120LBSat.lean
  python im-results/agent3-tnf-raw120/generate_sibling.py 1LB
  target=im-results/agent3-tnf-raw120/1lb/Raw120OneLBData.lean
elif [ "$TARGET" = weighted-tnf-raw120-1la ]; then
  python im-results/agent3-tnf-raw120/generate_sibling.py 1LA
  target=im-results/agent3-tnf-raw120/1la/Raw120OneLAData.lean
elif [ "$TARGET" = weighted-tnf-raw120-1lf ]; then
  python im-results/agent3-tnf-raw120/generate_sibling.py 1LF
  target=im-results/agent3-tnf-raw120/1lf/Raw120OneLFData.lean
elif [ "$TARGET" = weighted-tnf-raw120-0lb ]; then
  python im-results/agent3-tnf-raw120/generate_sibling.py 0LB
  target=im-results/agent3-tnf-raw120/0lb/Raw120ZeroLBData.lean
elif [ "$TARGET" = weighted-tnf-raw120-0lf ]; then
  python im-results/agent3-tnf-raw120/generate_sibling.py 0LF
  target=im-results/agent3-tnf-raw120/0lf/Raw120ZeroLFData.lean
elif [ "$TARGET" = weighted-tnf-raw120-la-carry ]; then
  target=im-results/agent3-tnf-raw120/Raw120LACarry.lean
elif [ "$TARGET" = weighted-tnf-raw120-0ra ]; then
  python im-results/agent3-tnf-raw120/make_ra_phases.py im-results/agent3-tnf-raw120/Raw120RAPhases.lean
  python im-results/agent3-tnf-raw120/make_ra_bidfa.py
  python im-results/agent3-tnf-raw120/make_ra423_block.py
  python im-results/agent3-tnf-raw120/generate_sibling.py 0RA
  target=im-results/agent3-tnf-raw120/0ra/Raw120RAData.lean
elif [ "$TARGET" = weighted-tnf-raw120-ra-phases ]; then
  python im-results/agent3-tnf-raw120/make_ra_phases.py im-results/agent3-tnf-raw120/Raw120RAPhases.lean
  python im-results/agent3-tnf-raw120/make_ra_bidfa.py
  target=im-results/agent3-tnf-raw120/Raw120RAPhases.lean
  python tools/lean_compile_closure.py --workdir /tmp/a3-raw120-bidfa --jobs 4 im-results/agent3-tnf-raw120/Raw120RABiDFA.lean | tee /tmp/a3-raw120-bidfa.log
  if grep -Eq 'sorryAx|native_decide' /tmp/a3-raw120-bidfa.log; then exit 1; fi
elif [ "$TARGET" = weighted-tnf-raw120-la ]; then
  python im-results/agent3-tnf-raw120/generate_la.py
  target=im-results/agent3-tnf-raw120/la/Raw120LAData.lean
fi
python tools/lean_compile_closure.py --workdir /tmp/a3-raw120 --jobs 4 "$target" | tee /tmp/a3-raw120.log
if grep -Eq 'sorryAx|native_decide' /tmp/a3-raw120.log; then
  echo "Forbidden proof placeholder or native_decide" >&2
  exit 1
fi
;;
raw118-canonical-cut-compile-only-the-new-conditional-raw118-quotient-cut)
shift
set -euo pipefail
python - <<'PY'
import hashlib, json, pathlib, subprocess, os
d = pathlib.Path("/tmp/raw118-cut")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def one(root, name):
    paths = list(root.rglob(name))
    assert len(paths) == 1, (root, name, paths)
    return paths[0]
def load(p):
    return json.loads(p.read_text())
s68 = load(one(d/"68", "a31-canonical68-summary.json"))
s74 = load(one(d/"74", "a31-canonical74-summary.json"))
assert s68["theorem"] == "BB6.Agent6Canonical68E1ParentGraft.exact_at_target"
assert s68["after_six_additional_e1_parent_cuts"] == 68
assert s68["common_weighted_bound_floor"] == 6766859
assert s68["canonical76_run_id"] == 45647053824
assert s68["canonical77_run_id"] == 45554648116
assert s74["source_revision"] == s68["source_revision"]
assert s74["lean_version"] == subprocess.check_output(["lean","--version"], text=True).strip()
obj68 = one(d/"68", "Canonical68E1ParentGraft.olean")
obj74 = one(d/"68", "Canonical74Raw109Raw123Graft.olean")
assert sha(obj68) == s68["olean_sha256"]
assert sha(obj74) == s68["canonical74_olean_sha256"] == s74["olean_sha256"]
assert sha(pathlib.Path("im-results/agent6-e1-parent-consumer/Canonical68E1ParentGraft.lean")) == s68["source_sha256"]
assert sha(pathlib.Path("im-results/agent31-shared-core/Canonical74Raw109Raw123Graft.lean")) == s74["source_sha256"]
interface_manifest = one(d/"74", "a31-parent-interfaces-manifest.json")
assert sha(interface_manifest) == s68["parent_interface_manifest_sha256"] == s74["parent_interface_manifest_sha256"]
interfaces = one(d/"74", "Raw109Cut.olean").parent
shared = one(d/"76", "CanonicalTwoParentRosterOnly.olean").parent
core = one(d/"77", "CanonicalRaw114Accepted.olean").parent
version = subprocess.check_output(["lean","--version"], text=True).strip()
compiler = pathlib.Path(subprocess.check_output(["lean","--print-prefix"], text=True).strip())/"bin/lean"
s76 = load(one(d/"76", "canonical76-base.json"))
assert s76["residual_count"] == 76
assert sha(shared/"CanonicalTwoParentRosterOnly.olean") == s76["modules"]["CanonicalTwoParentRosterOnly"]["olean_sha256"]
assert sha(core/"CanonicalRaw114Accepted.olean") == s76["modules"]["CanonicalRaw114Accepted"]["accepted_artifact_olean_sha256"]
manifests = [(load(interface_manifest), interfaces),
             (load(one(d/"76", "canonical77-base-manifest.json")), core),
             (load(one(d/"76", "raw107-shared-manifest.json")), shared)]
for manifest, location in manifests:
    assert manifest["lean_version"] == version
    assert manifest["lean_binary"]["sha256"] == sha(compiler)
    for entry in manifest["modules"]:
        obj = location/entry["olean_path"]
        assert obj.is_file() and sha(obj) == entry["olean_sha256"], (location, entry["module"])
# The original accepted 68 audit used this exact import ordering.
path = ":".join(map(str,[obj68.parent, interfaces, shared, core]))
with open(os.environ["GITHUB_ENV"],"a") as out:
    out.write("LEAN_PATH="+path+"\n")
(d/"lean-path.txt").write_text(path+"\n")
PY
mkdir -p /tmp/raw118-cut/output
export LEAN_PATH="$(cat /tmp/raw118-cut/lean-path.txt)"
lean -o /tmp/raw118-cut/output/Raw118CanonicalCut.olean im-results/agent16-raw118/Raw118CanonicalCut.lean 2>&1 | tee /tmp/raw118-cut/output/audit.log
for theorem in parent_root sound_cut parent_count68 count67 sound67 exact_at_target; do
  python im-results/agent4-raw109/audit_axioms.py /tmp/raw118-cut/output/audit.log "BB6.Agent16Raw118CanonicalCut.$theorem"
done
cp im-results/agent16-raw118/Raw118CanonicalCut.lean /tmp/raw118-cut/output/
;;
raw60-graft-verify-source-compatibility-and-assemble-the-raw60-canonical-graft)
shift
set -euo pipefail
if [[ -z "$ARTIFACT_RUN_ID" ]]; then
  echo "raw60_artifact_run_id is required for this target"
  exit 1
fi
git fetch --no-tags origin "$ARTIFACT_SHA"
for f in \
  im-results/agent1-raw60/specs.json \
  im-results/agent1-raw60/generate.py \
  im-results/agent1-raw60/Raw60RootCut.lean \
  im-results/agent13-coverage/unpack.py \
  im-results/agent31-three-hole-tnf/generate_sweeps.py \
  im-results/agent31-three-hole-tnf/generate_four_hole.py \
  im-results/agent10-tnf-multipump/ZipThreeHoleAudit.lean \
  im-results/agent10-tnf-multipump/ZipAuditCore.lean \
  im-results/agent31-three-hole-tnf/ThreeHoleAudit.lean; do
  old_sha="$(git rev-parse "$ARTIFACT_SHA:$f")"
  new_sha="$(git rev-parse "HEAD:$f")"
  if [[ "$old_sha" != "$new_sha" ]]; then
    echo "Artifact source mismatch: $f"
    exit 1
  fi
done
children="$(python -c 'import json,os; print(" ".join(json.loads(os.environ["RAW60_SHARD_CHILDREN"])))')"
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
for child in $children; do
  python im-results/agent1-raw60/generate.py "$child"
done
python tools/lean_compile_closure.py --workdir /tmp/raw60-root --jobs 4 im-results/agent1-raw60/Raw60RootProgress.lean
cp /tmp/raw60-root/*.olean /tmp/raw60-assembled/
for child in $children; do
  cp "im-results/agent1-raw60/Raw60A${child}Data.lean" /tmp/raw60-assembled/
done
cp im-results/agent1-raw60/Raw60RootAssembly.lean /tmp/raw60-assembled/
cd /tmp/raw60-assembled
export LEAN_PATH="$PWD"
for child in $children; do
  lean -o "Raw60A${child}Data.olean" "Raw60A${child}Data.lean"
done
for child in 0RC 0RE 0LD 0RF 0LB 1LA 1LB 1LC 1RF; do
  test -f "Raw60A${child}Data.olean" || { echo "missing Raw60A${child}Data.olean"; exit 1; }
done
lean -o Raw60RootAssembly.olean Raw60RootAssembly.lean
cd "$GITHUB_WORKSPACE"
python im-results/agent10-tnf-raw87/generate.py
python im-results/agent10-tnf-raw91/generate.py
python im-results/agent10-tnf-multipump/generate.py 66 70 80
python im-results/agent10-tnf-multipump/generate.py 68 72 82
python im-results/agent10-tnf-multipump/generate.py 86 88 92 93 97 98 100 101 102 104
python tools/lean_compile_closure.py --workdir /tmp/raw60-canonical --jobs 4 im-results/agent1-raw60/Raw60CanonicalMembership.lean
cp /tmp/raw60-canonical/*.olean /tmp/raw60-assembled/
cp im-results/agent1-raw60/Raw60CanonicalGraft.lean /tmp/raw60-assembled/
cd /tmp/raw60-assembled
export LEAN_PATH="$PWD"
lean -o Raw60CanonicalGraft.olean Raw60CanonicalGraft.lean | tee /tmp/raw60-canonical-graft.log
if grep -Eq 'sorryAx|native_decide' /tmp/raw60-canonical-graft.log; then exit 1; fi
;;
raw10canonical76-compile-and-audit-exact-b0-1lc-membership-in-canonical76)
shift
set -euo pipefail
cp im-results/agent50-weighted-tnf-pilot/Canonical76Raw10Membership.lean /tmp/a50-canonical/
cd /tmp/a50-canonical
export LEAN_PATH="$PWD"
test -s CanonicalTwoParentGraft.olean
sha256sum CanonicalTwoParentGraft.olean > /tmp/a50-canonical-core.sha256
lean -o Canonical76Raw10Membership.olean Canonical76Raw10Membership.lean 2>&1 | tee /tmp/a50-raw10-membership.log
if grep -Eq 'sorryAx|native_decide' /tmp/a50-raw10-membership.log; then
  echo "Forbidden proof placeholder or native_decide found in canonical76 raw10 membership" >&2
  exit 1
fi
python3 - <<'PY'
import hashlib, json, os, pathlib, re
log = pathlib.Path("/tmp/a50-raw10-membership.log").read_text()
required = (
    "BB6.Agent50Canonical76Raw10.raw10Parent_in_roster76",
    "BB6.Agent50Canonical76Raw10.raw10Parent_exact_member",
    "BB6.Agent50Canonical76Raw10.parentEntries_count",
    "BB6.Agent50Canonical76Raw10.otherRoster_count",
)
allowed = {"propext", "Classical.choice", "Quot.sound"}
profiles = {
    name: {x.strip() for x in axioms.split(",") if x.strip()}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
}
for name in required:
    if name not in profiles:
        raise SystemExit("missing axiom profile: " + name)
    bad = profiles[name] - allowed
    if bad:
        raise SystemExit(f"{name}: unexpected axioms {sorted(bad)}")
    print(f"{name}: {sorted(profiles[name])}")
def digest(path):
    h = hashlib.sha256()
    with pathlib.Path(path).open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()
manifest = {
    "claim": "B0=1LC is exactly one of the 76 canonical quotient representatives after raw107 and raw114 grafts; the other list has 75 entries. This is membership only, not a safety cover.",
    "source_revision": os.environ.get("GITHUB_SHA"),
    "canonical77_artifact_run_id": 45554648116,
    "canonical77_artifact_name": "canonical77-certified",
    "lean_version": pathlib.Path("/tmp/a50-lean-version.txt").read_text().strip(),
    "canonical_two_parent_graft_olean_sha256": pathlib.Path("/tmp/a50-canonical-core.sha256").read_text().split()[0],
    "membership_source_sha256": digest("Canonical76Raw10Membership.lean"),
    "membership_olean_sha256": digest("Canonical76Raw10Membership.olean"),
    "residual_count_before_isolation": 76,
    "isolated_parent_count": 1,
    "other_residual_count": 75,
    "theorem_axioms": {name: sorted(profiles[name]) for name in required},
}
pathlib.Path("Canonical76Raw10Membership.json").write_text(
    json.dumps(manifest, indent=2, sort_keys=True) + "\n"
)
PY
;;
raw124-0lf-complement-generate-and-verify-complete-child-certificate)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
D=im-results/agent7-raw124-zeroLF1RE
G=/tmp/a7-raw124-generated
W=/tmp/a7-raw124-closure
STEM="Raw124ZeroLF${CHILD}"
NS="BB6.Agent7Raw124ZeroLF${CHILD}"
if [[ "$CHILD" == 0RA || "$CHILD" == 1RB ]]; then STEM="Agent7$STEM"; fi
if [[ "$CHILD" == 1LA ]]; then
  D=im-results/agent32-raw124-0lf1la
  NS=BB6.Agent32Raw124ZeroLF1LA
  test "$(git hash-object im-results/agent2-tnf-raw124/Raw124FastAudit.lean)" = "6a6086dd9e41d924606a7ce9b1784d0486f04220"
  test "$(git hash-object im-results/agent4-two-sided-automata/TwoSidedAutomata.lean)" = "c04bf81e19d55b3d028c714e628246a4b917f03c"
  GEN="$D/generate_1la.py"
  python "$GEN" "$G"
  provenance=(--provenance-input "$GEN" --provenance-input im-results/agent2-tnf-raw124/fast_partition.cpp --provenance-input im-results/agent2-tnf-raw124/generate_0lf_0ra.py)
  for f in "$D"/*.b64; do provenance+=(--provenance-input "$f"); done
else
  GEN="$D/generate.py"
  python "$GEN" "$G" "$CHILD"
  provenance=(--provenance-input "$GEN")
fi
export NS
case "$CHILD" in 0RE) B=597;; 1RE) B=271;; 0LE) B=2455;; 1LC) B=332;; 1RA) B=2931;; 1LB) B=688;; 1LE) B=356;; 0RA) B=430;; 1RB) B=1088;; 1LA) B=1045;; *) exit 2;; esac
overrides=()
while IFS= read -r f; do
  mod="$(basename "$f" .lean)"
  overrides+=(--override "$mod=$f")
done < <(find "$G" -maxdepth 1 -type f -name "${STEM}*.lean" ! -name "$STEM.lean" | sort)
python tools/lean_compile_closure.py --source-root "$G" --workdir "$W" --jobs 4 --manifest /tmp/a7-raw124.manifest.json --theorem "${NS}.bound_all" --parent-table "1RB---_1RC---_0RD---_1LD1RE_---1LF_${CHILD}0LF" --weighted-bound "$B" --artifact-name "raw124-0lf-${CHILD}-source-accepted" "${provenance[@]}" "${overrides[@]}" "$G/$STEM.lean" 2>&1 | tee /tmp/a7-raw124.log
if grep -Eq 'sorryAx|native_decide' /tmp/a7-raw124.log; then exit 1; fi
python - <<'PY'
import os, pathlib, re
log=pathlib.Path('/tmp/a7-raw124.log').read_text()
name=os.environ['NS']+'.bound_all'
matches=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)
profiles={n:{x.strip() for x in a.split(',') if x.strip()} for n,a in matches}
for n in re.findall(r"'([^']+)' does not depend on any axioms",log):
    profiles[n]=set()
assert name in profiles, name
assert profiles[name] <= {'propext','Classical.choice','Quot.sound'}, profiles[name]
PY
git rev-parse HEAD > "$W/SOURCE_COMMIT"
;;
raw124-0lb-residual-graft-source-check-the-three-late-residual-bounds-and-consume-the-exact-complement)
shift
set -euo pipefail
D=im-results/agent2-tnf-raw124
W=/tmp/raw124-0lb-complete
OLD=/tmp/raw124-0lb-cut/closure
AUX=/tmp/raw108-lb0-c
mkdir -p "$W/generated"
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python "$D/generate_m448_blocks.py" "$W/generated"
(cd "$W/generated"; python "$GITHUB_WORKSPACE/$D/gen_late264.py"; python "$GITHUB_WORKSPACE/$D/gen_late267.py")
# Both archives contain exact original sources. Prefer the cut archive
# for common modules and use the Raw108 archive for missing modules.
# The closure compiler checks the cut archive's source/object identities.
declare -A seen
overrides=()
for ROOT in "$OLD" "$AUX"; do
  while IFS= read -r src; do
    mod="${src#"$ROOT"/}"
    mod="${mod%.lean}"
    mod="${mod//\//.}"
    if [[ -z "${seen[$mod]+x}" ]]; then
      seen[$mod]=1
      overrides+=(--override "$mod=$src")
    fi
  done < <(find "$ROOT" -type f -name '*.lean' | sort)
done
overrides+=(--override "Raw124M448Kid4=$W/generated/Raw124M448Kid4.lean")
overrides+=(--override "Raw124M448Kid4Packed=$W/generated/Raw124M448Kid4Packed.lean")
overrides+=(--override "Raw124M448Kid4Proof=$W/generated/Raw124M448Kid4Proof.lean")
overrides+=(--override "Raw124M448Kid10=$W/generated/Raw124M448Kid10.lean")
overrides+=(--override "Raw124M448Kid10Packed=$W/generated/Raw124M448Kid10Packed.lean")
overrides+=(--override "Raw124M448Kid10Proof=$W/generated/Raw124M448Kid10Proof.lean")
overrides+=(--override "Raw124M448Kid16=$W/generated/Raw124M448Kid16.lean")
overrides+=(--override "Raw124M448Kid16Packed=$W/generated/Raw124M448Kid16Packed.lean")
overrides+=(--override "Raw124M448Kid16Proof=$W/generated/Raw124M448Kid16Proof.lean")
THEOREM=BB6.Agent2Raw124ZeroLBComplete.bound_all
python tools/lean_compile_closure.py --source-root "$OLD" --source-root "$AUX" --source-root "$W/generated" "${overrides[@]}" --workdir "$W/closure" --jobs 1 --precompiled-manifest /tmp/raw124-0lb-cut/manifest.json --precompiled-dir "$OLD" --manifest "$W/manifest.json" --theorem "$THEOREM" --weighted-bound 4136175 --parent-table '1RB---_1RC---_0RD---_1LD1RE_---1LF_---0LB' "$D/Raw124ZeroLBComplete.lean" | tee "$W/audit.log"
python im-results/agent4-raw109/audit_axioms.py "$W/audit.log" "$THEOREM" BB6.Agent2Raw124ZeroLBComplete.no_open BB6.Agent2.Raw124M264.bound BB6.Agent4.Raw124M267.bound BB6.Agent4.Raw124M448.bound
;;
combined106-ingest-exact-champion-witness-into-canonical-78-mixed-bound-roster)
shift
set -euo pipefail
work="$PWD/.tmp/a13-canonical78-exact"
mkdir -p "$work/imports"
python3 - <<'PY'
import base64, io, lzma, pathlib, tarfile
root = pathlib.Path(".tmp/a13-canonical78-exact/imports")
p = pathlib.Path("im-results/agent42-champion-terminal")
with tarfile.open(fileobj=io.BytesIO(base64.b64decode((p/"TerminalProofs.tar.xz.b64").read_text())), mode="r:xz") as a:
    member = next(m for m in a.getmembers() if pathlib.PurePosixPath(m.name).name == "TerminalFinish.lean")
    (root/"TerminalFinish.lean").write_bytes(a.extractfile(member).read())
(root/"TerminalLeft.lean").write_bytes(lzma.decompress(base64.b64decode((p/"TerminalLeftExact.lean.xz.b64").read_text())))
PY
printf '%s  %s\n' 12329036c66c3846f9261167b8f9aebd1778d9b6ea6044309956c2fa0b3e49b7 "$work/imports/TerminalFinish.lean" | sha256sum -c -
printf '%s  %s\n' 1bce2075fc4e0cd7d740fb71b3796088b190ddb6766e04640d992dadd1b650ff "$work/imports/TerminalLeft.lean" | sha256sum -c -
python tools/lean_compile_closure.py \
  im-results/agent47-rooted-tnf/Canonical78ExactComposition.lean \
  --override TerminalBridge=im-results/agent42-champion-terminal/TerminalBridge.lean \
  --override OuterLCIncPrelude=im-results/agent8-counted-reset/OuterLCIncPrelude.lean \
  --override M0OddResidueSeven=im-results/agent41-m0-n16r7/M0OddResidueSeven.lean \
  --override M0EvenEightValuationEncoding=im-results/agent48-counted-inc0/M0EvenEightValuationEncoding.lean \
  --override M2EvenResidueTwo=im-results/agent42-champion-terminal/M2EvenResidueTwo.lean \
  --workdir "$work/build" --jobs 8 | tee "$work/compile.log"
python3 - "$work/compile.log" <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = (
    "champion_score_gt_7014",
    "champion_compatible_root",
    "champion_not_weighted_7014",
    "champion_in_canonical_roster",
    "champion_raw_witness",
    "cover_at_champion_score",
    "exact_from_canonical78_at_champion_score",
)
for name in names:
    m = re.search(r"'[^']*\."+name+r"' depends on axioms: \[([^\]]*)\]", log)
    if not m:
        raise SystemExit("missing axiom audit: "+name)
    used = {x.strip() for x in m.group(1).split(",") if x.strip()}
    if not used <= allowed:
        raise SystemExit(f"nonstandard axioms: {name}: {used-allowed}")
    print(f"{name}: {sorted(used)}")
PY
;;
check-check-exact-raw10-rectangle-5-compressed-first-hole-coverage)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
D=im-results/agent49-raw10-box5
W="$D/generated"
mkdir -p "$W"
tar -xJf "$D/source.tar.xz" -C "$W"
tar -xJf "$D/proof-source.tar.xz" -C "$W"
python "$D/fix_core.py" "$W/Box5Core.lean"
bash "$W/replay-proof.sh"
Q=im-results/agent49-raw10-box18-24/generated
mkdir -p "$Q"
tar -xJf im-results/agent49-raw10-box18-24/source.tar.xz -C "$Q"
(cd "$Q"; python3 generate.py)
python im-results/agent13-block-far/generate.py "$Q" '1RB0RD_1LC1LB_0LE1RA_0LC0RA_1LF1LD_1RD---'
S=im-results/agent49-domain-blockfar
tar -xJf "$S/domain-source.tar.xz" -C "$S"
python "$S/build_box7.py"
python tools/lean_compile_closure.py --workdir /tmp/a49-box5-proof --jobs 2 --source-root "$W" --source-root "$Q" im-results/agent49-raw10-refined-cut/Raw10RefinedBox7.lean | tee /tmp/a49-box5-proof.log
if grep -Eq 'sorryAx|native_decide' /tmp/a49-box5-proof.log; then exit 1; fi
for thm in \
  BB6.Agent49Box5.sourceBound \
  BB6.Agent49Raw10RefinedBox7.sourceBound7 \
  BB6.Agent49Raw10RefinedBox7.open31 \
  BB6.Agent49Raw10RefinedBox7.open29 \
  BB6.Agent49Raw10RefinedBox7.parentCover31 \
  BB6.Agent49Raw10RefinedBox7.parentCover29; do
  python im-results/agent4-raw109/audit_axioms.py /tmp/a49-box5-proof.log "$thm"
done
python tools/lean_compile_closure.py --manifest-only \
  --workdir /tmp/a49-box5-proof \
  --artifact-dir /tmp/a49-box5-proof \
  --manifest /tmp/a49-box5-proof/manifest.json \
  --source-root "$W" --source-root "$Q" \
  --label "Raw10 box5 and box7 source-checked Covers with conditional 31-box parent adapter" \
  --theorem BB6.Agent49Box5.sourceBound \
  --weighted-bound 160 \
  --artifact-name raw10-box5-box7-source-closure \
  --provenance-input "$D/source.tar.xz" \
  --provenance-input "$D/proof-source.tar.xz" \
  --provenance-input "$D/fix_core.py" \
  --provenance-input im-results/agent49-raw10-box18-24/source.tar.xz \
  --provenance-input im-results/agent49-domain-blockfar/domain-source.tar.xz \
  --provenance-input im-results/agent49-domain-blockfar/build_box7.py \
  --provenance-input im-results/agent13-block-far/generate.py \
  --provenance-input im-results/agent13-coverage/unpack.py \
  --provenance-input tools/lean_compile_closure.py \
  im-results/agent49-raw10-refined-cut/Raw10RefinedBox7.lean
;;
raw10-box18to24-canonical76-reconstruct-held-leaf-source-dependencies)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python im-results/agent10-tnf-raw87/generate.py
python im-results/agent10-tnf-raw91/generate.py
python im-results/agent10-tnf-multipump/generate.py 66 70 80
python im-results/agent10-tnf-multipump/generate.py 68 72 82
python im-results/agent10-tnf-multipump/generate.py 86 88 92 93 97 98 100 101 102 104
root=im-results/agent11-raw107
python "$root/generate.py"
python "$root/generate_rc.py"
python "$root/generate_re.py"
python "$root/generate_more.py" 1RE 1LC 1LE 1LB 0RF 1RF 0LE
python "$root/generate_partial.py" 0LF 1LA 1LF
for prefix in Raw107RD Raw107RC Raw107RE Raw107B1RE Raw107B1LC Raw107B1LE Raw107B1LB Raw107B0RF Raw107B1RF Raw107B0LE Raw107B0LF Raw107B1LA Raw107B1LF; do
  python im-results/agent10-tnf-multipump/chunk_checks.py "$root" "$prefix" --limit 180
done
(
  cd im-results/agent47-raw114-cut
  python paired_counter.py
  python long_sweep.py
  printf '%s\n' 0LA 0LB 0LC 0LF 0RA 0RB 0RC 0RF 1LA 1LB 1LC 1LF 1RA 1RB 1RC 1RF | xargs -P 4 -I{} python generate_complete.py {}
  python generate_complete.py --combine
)
test -s im-results/agent47-raw114-cut/Raw114CompleteData.lean
test "$(find im-results/agent47-raw114-cut -maxdepth 1 -name 'Raw114Complete*Kid*.lean' | wc -l)" -eq 384
python im-results/agent13-block-far/generate.py im-results/agent13-block-far
python im-results/agent13-cross-route-pilot/analyze_b0_1lc_sidewitness_cover.py
mkdir -p .tmp/a13-heldleaf109/imports
python3 -c "import base64,io,pathlib,tarfile; p=pathlib.Path('im-results/agent42-champion-terminal/TerminalProofs.tar.xz.b64'); d=base64.b64decode(p.read_text()); tarfile.open(fileobj=io.BytesIO(d),mode='r:xz').extractall('.tmp/a13-heldleaf109/imports',filter='data')"
python3 -c "import base64,lzma,pathlib; p=pathlib.Path('im-results/agent42-champion-terminal/TerminalLeftExact.lean.xz.b64'); pathlib.Path('.tmp/a13-heldleaf109/imports/TerminalLeft.lean').write_bytes(lzma.decompress(base64.b64decode(p.read_text())))"
echo "12329036c66c3846f9261167b8f9aebd1778d9b6ea6044309956c2fa0b3e49b7  .tmp/a13-heldleaf109/imports/TerminalFinish.lean" | sha256sum -c -
echo "1bce2075fc4e0cd7d740fb71b3796088b190ddb6766e04640d992dadd1b650ff  .tmp/a13-heldleaf109/imports/TerminalLeft.lean" | sha256sum -c -
;;
raw10-box18to24-canonical76-merge-and-validate-canonical77-and-raw107-precompiled-manifests)
shift
set -euo pipefail
cp -an /tmp/a47-canonical/. /tmp/a31-base/
python3 - <<'PY'
import hashlib, json, pathlib
root = pathlib.Path("/tmp/a31-base")
base_path = root / "manifest/canonical77-base-manifest.json"
raw_path = root / "manifest/raw107-shared-manifest.json"
base = json.loads(base_path.read_text())
raw = json.loads(raw_path.read_text())
if base["lean_version"] != raw["lean_version"]:
    raise SystemExit("canonical77/raw107 Lean versions differ")
if base["lean_binary"]["sha256"] != raw["lean_binary"]["sha256"]:
    raise SystemExit("canonical77/raw107 Lean compiler binaries differ")
base_modules = {x["module"]: x for x in base["modules"]}
raw_modules = {x["module"]: x for x in raw["modules"]}
if not {"CanonicalTwoParentGraft", "CanonicalRaw114Accepted"} <= set(base_modules):
    raise SystemExit("canonical77 base manifest lacks required two-parent modules")
if "Raw107ParentClosure" not in raw_modules:
    raise SystemExit("raw107 shared manifest lacks Raw107ParentClosure")
merged = dict(base_modules)
for name, entry in raw_modules.items():
    if name in merged:
        for field in ("source_sha256", "project_imports", "olean_sha256", "import_closure_sha256", "module_identity_sha256"):
            if merged[name].get(field) != entry.get(field):
                raise SystemExit(f"conflicting precompiled identity for {name}: {field}")
    merged[name] = entry
for name, entry in merged.items():
    artifact = root / entry["olean_path"]
    if not artifact.is_file():
        raise SystemExit(f"precompiled object missing for {name}: {artifact}")
combined = dict(raw)
combined["modules"] = [merged[name] for name in sorted(merged)]
combined["module_count"] = len(combined["modules"])
combined["precompiled_core"] = {
    "kind": "merged canonical77 base plus raw107 shared core",
    "canonical77_manifest_sha256": hashlib.sha256(base_path.read_bytes()).hexdigest(),
    "raw107_manifest_sha256": hashlib.sha256(raw_path.read_bytes()).hexdigest(),
}
out = root / "manifest/combined-canonical77-raw107-manifest.json"
out.write_text(json.dumps(combined, indent=2, sort_keys=True) + "\n")
print(f"Validated {len(base_modules)} canonical77 and {len(raw_modules)} raw107 modules; merged {len(merged)} precompiled objects.")
PY
;;
raw124-1lb-fast-cut-graft-the-eight-residual-certificates-onto-the-accepted-partial-cut)
shift
set -euo pipefail
D=im-results/agent2-tnf-raw124
W=/tmp/raw124-1lb-complete
mkdir -p "$W"
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
mv /tmp/raw124-old-cut/closure /tmp/raw124-old-objects
# The original upload copied only Raw124New1LB* into its top level;
# Raw125Shard_* and every other original dependency are in closure/.
# Use the archived source for each reused module, avoiding ambiguous
# duplicate basenames in the current repository.
OLD=/tmp/raw124-old-objects
mapfile -t old_sources < <(find "$OLD" -type f -name '*.lean' | sort)
overrides=()
for src in "${old_sources[@]}"; do
  mod="${src#"$OLD"/}"
  mod="${mod%.lean}"
  mod="${mod//\//.}"
  overrides+=(--override "$mod=$src")
done
python tools/lean_compile_closure.py --source-root "$OLD" "${overrides[@]}" --manifest-only --artifact-dir /tmp/raw124-old-objects --manifest "$W/base.json" --label "accepted Raw124 partial cut from run 45750346651" "$OLD/Raw124New1LBCut.lean"
# The old artifact contains the copied source alongside each compiled object.
# Reuse only after establishing exact byte identity of the complete base closure.
python - "$W/base.json" <<'PY'
import hashlib, json, pathlib, sys
base=json.load(open(sys.argv[1]))
root=pathlib.Path('/tmp/raw124-old-objects')
for m in base['modules']:
    src=root / (m['module'].replace('.','/')+'.lean')
    assert hashlib.sha256(src.read_bytes()).hexdigest()==m['source_sha256'],m['module']
print('Exact accepted-source identities:',len(base['modules']))
PY
python "$D/generate_1lb_wide.py" --out "$D/wide-generated"
THEOREM=BB6.Agent2Raw124OneLBComplete.bound_all
python tools/lean_compile_closure.py --source-root "$OLD" "${overrides[@]}" --workdir "$W/closure" --jobs 4 --precompiled-manifest "$W/base.json" --precompiled-dir /tmp/raw124-old-objects --manifest "$W/manifest.json" --theorem "$THEOREM" --weighted-bound 3006 --parent-table '1RB---_1RC---_0RD---_1LD1RE_---1LF_---1LB' "$D/Raw124OneLBComplete.lean" | tee "$W/audit.log"
python im-results/agent4-raw109/audit_axioms.py "$W/audit.log" "$THEOREM"
python im-results/agent4-raw109/audit_axioms.py "$W/audit.log" BB6.Agent2Raw124OneLBComplete.no_open
;;
raw118-parent-assembly-compose-and-source-check-the-complete-raw118-parent-residual-cover)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python im-results/agent10-tnf-raw87/generate.py
python im-results/agent10-tnf-raw91/generate.py
python im-results/agent10-tnf-multipump/generate.py 66 70 80
python im-results/agent10-tnf-multipump/generate.py 68 72 82
python im-results/agent10-tnf-multipump/generate.py 86 88 92 93 97 98 100 101 102 104
python im-results/agent16-raw118/generate_partial.py /tmp/raw118-data
python im-results/agent16-raw118/emit_symbolic.py /tmp/raw118-data
D=im-results/agent40-raw118-independent
python "$D/generate_independent.py" > "$D/Raw118Independent.lean"
python "$D/generate_phasegraph.py" --modules
python "$D/generate_recursive_counter.py" > "$D/Raw118Recursive.lean"
python "$D/generate_recursive_more.py" > "$D/Raw118RecursiveMore.lean"
python im-results/agent16-raw118/bidfa_emit.py > im-results/agent16-raw118/Raw118BiDFA.lean
python im-results/agent16-raw118/tree_emit.py > im-results/agent16-raw118/Raw118Tree.lean
python im-results/agent16-raw118/generate_late_traces.py /tmp/raw118-data
python im-results/agent16-raw118/search_tree_bank.py /tmp/raw118-data
python im-results/agent40-raw118-independent/merge_wide_artifacts.py /tmp/raw118-wide-artifacts /tmp/raw118-merge/raw118-wide-merged im-results/agent1-bidfa-sat/wide-generated
python im-results/agent1-bidfa-sat/emit_raw118.py > im-results/agent1-bidfa-sat/Raw118SatHits.lean
python "$D/run_summary.py" 430 437 440 456 1181 3908 1120 1127 1174 1326 1390 1391 1392 1816 2867 3921 4093 4125 4342 4443
python im-results/agent16-raw118/emit_consumer.py /tmp/raw118-data --accounted
python - <<'PY'
import json
widths=json.load(open("im-results/agent1-bidfa-sat/raw118-wide-widths.json"))
groups={"wide-merged":[f"Raw118Wide{i}" for i in widths], "sparse-complete":["Raw118Sparse"]}
json.dump({"artifact_prefix":"raw118","allow_mixed_revisions":True,"groups":groups},open("/tmp/raw118-merge-config.json","w"))
PY
python im-results/agent4-raw109/merge_shards.py /tmp/raw118-merge /tmp/raw118-consumer-union /tmp/raw118-merge-config.json
cp -a /tmp/raw118-consumer-union im-results/agent16-raw118/precompiled-union
;;
check-check-raw10-box27-masked-binary-counter)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
W=/tmp/raw10-box27-masked
D=im-results/agent49-raw10-box27
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent49.Box27MaskedCounter.never "$D/Box27MaskedCounter.lean" 2>&1 | tee /tmp/raw10-box27-masked.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-masked.log BB6.Agent49.Box27MaskedCounter.carry_return BB6.Agent49.Box27MaskedCounter.padded_live BB6.Agent49.Box27MaskedCounter.never
python tools/lean_compile_closure.py --workdir "$W-3" --jobs 4 --manifest "$W-3/manifest.json" --theorem BB6.Agent49.Box27MaskedCounter3.never "$D/Box27MaskedCounter3.lean" 2>&1 | tee /tmp/raw10-box27-masked3.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-masked3.log BB6.Agent49.Box27MaskedCounter3.carry_return BB6.Agent49.Box27MaskedCounter3.padded_live BB6.Agent49.Box27MaskedCounter3.never
python tools/lean_compile_closure.py --workdir "$W-shifted" --jobs 4 --manifest "$W-shifted/manifest.json" --theorem BB6.Agent49.Box27ShiftedCounter.never "$D/Box27ShiftedCounter.lean" 2>&1 | tee /tmp/raw10-box27-shifted.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-shifted.log BB6.Agent49.Box27ShiftedCounter.carry_return BB6.Agent49.Box27ShiftedCounter.padded_live BB6.Agent49.Box27ShiftedCounter.never
python tools/lean_compile_closure.py --workdir "$W-shifted3" --jobs 4 --manifest "$W-shifted3/manifest.json" --theorem BB6.Agent49.Box27ShiftedCounter3.never "$D/Box27ShiftedCounter3.lean" 2>&1 | tee /tmp/raw10-box27-shifted3.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-shifted3.log BB6.Agent49.Box27ShiftedCounter3.carry_return BB6.Agent49.Box27ShiftedCounter3.padded_live BB6.Agent49.Box27ShiftedCounter3.never
python tools/lean_compile_closure.py --workdir "$W-shifted12" --jobs 4 --manifest "$W-shifted12/manifest.json" --theorem BB6.Agent49.Box27ShiftedCounter12.never "$D/Box27ShiftedCounter12.lean" 2>&1 | tee /tmp/raw10-box27-shifted12.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-shifted12.log BB6.Agent49.Box27ShiftedCounter12.carry_return BB6.Agent49.Box27ShiftedCounter12.padded_live BB6.Agent49.Box27ShiftedCounter12.never
;;
combined106-check-the-selected-residual-composition)
shift
set -euo pipefail
target=im-results/agent47-rooted-tnf/Combined106Roster.lean
if [ "$TARGET" = weighted-tnf-canonical-78 ] || [ "$TARGET" = weighted-tnf-canonical-78-exact ]; then target=im-results/agent47-rooted-tnf/Canonical78Roster.lean; fi
if [ "$TARGET" = weighted-tnf-canonical-two-parent ]; then target=im-results/agent47-rooted-tnf/CanonicalTwoParentGraft.lean; fi
if [ "$TARGET" = weighted-tnf-raw118-canonical76-membership ]; then target=im-results/agent40-raw118-independent/Raw118Canonical76Membership.lean; fi
if [ "$TARGET" = weighted-tnf-raw60-membership ]; then target=im-results/agent1-raw60/Raw60CanonicalMembership.lean; fi
if [ "$TARGET" = weighted-tnf-raw108-canonical ]; then target=im-results/agent10-raw108/Raw108Canonical78Bridge.lean; fi
if [ "$TARGET" = weighted-tnf-raw10-box ]; then target=im-results/agent49-box-complement/Raw10BoxBridge.lean; fi
if [ "$TARGET" = weighted-tnf-raw10-box8-cycle ]; then target=im-results/agent50-weighted-tnf-pilot/Raw10Box8CycleConsumer.lean; fi
if [ "$TARGET" = weighted-tnf-raw10-box0-halt ]; then target=im-results/agent50-weighted-tnf-pilot/Raw10Box0Halt.lean; fi
if [ "$TARGET" = weighted-tnf-raw10-short-frontier ]; then target=im-results/agent49-raw10-short-frontier/Raw10ShortBridge.lean; fi
if [ "$TARGET" = weighted-tnf-held-block-far ]; then
  python im-results/agent13-block-far/generate.py im-results/agent13-block-far
  target=im-results/agent13-block-far/HeldBlockConsumer.lean
fi
if [ "$TARGET" = weighted-tnf-sidewitness-multiparent ]; then target=im-results/agent2-sidewitness-multiparent/MultiParentBoxBridge.lean; fi
if [ "$TARGET" = weighted-tnf-raw120-partition ]; then
  python im-results/agent3-tnf-raw120/generate.py
  python im-results/agent3-tnf-raw120/generate_rb.py
  target=im-results/agent3-tnf-raw120/Raw120FourHoleFrontierIngestion.lean
fi
python tools/lean_compile_closure.py --workdir /tmp/a47-combined106 --jobs 4 "$target" | tee /tmp/a47-combined106.log
if grep -Eq 'sorryAx|native_decide' /tmp/a47-combined106.log; then
  echo "Forbidden proof placeholder or native_decide found in combined 106-residual closure" >&2
  exit 1
fi
;;
raw124-0lf-parent-frontier-merge-eleven-exact-child-source-closures)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python im-results/agent2-tnf-raw124/merge_0lf_artifacts.py \
  --artifacts-root /tmp/children \
  --generated-out /tmp/merged-generated \
  --precompiled-out /tmp/merged-precompiled \
  --manifest-out /tmp/merged.manifest.json 2>&1 | tee /tmp/merge.log
provenance=(--provenance-input im-results/agent2-tnf-raw124/merge_0lf_artifacts.py)
for child in 0LE 0RB 0RE 1LC 1RA 1RE 0RA 1LA 1LB 1LE 1RB; do
  if [[ "$child" == 0RB ]]; then
    manifest="/tmp/children/0RB/a4-raw124-0lf-0rb-closure/manifest.json"
  else
    manifest="/tmp/children/$child/a7-raw124.manifest.json"
  fi
  provenance+=(--provenance-input "$manifest")
done
python tools/lean_compile_closure.py \
  --source-root /tmp/merged-generated \
  --source-root im-results/agent12-raw124-0lf0le \
  --source-root im-results/agent2-tnf-raw124 \
  --source-root im-results/agent13-coverage \
  --source-root im-results/agent31-three-hole-tnf \
  --source-root im-results/agent4-two-sided-automata \
  --workdir /tmp/frontier-closure --jobs 4 \
  --manifest /tmp/frontier.manifest.json \
  --artifact-dir /tmp/frontier-closure \
  --precompiled-manifest /tmp/merged.manifest.json \
  --precompiled-dir /tmp/merged-precompiled \
  --theorem BB6.Agent2Raw124ZeroLFParentFrontier.parent_cut \
  --parent-table "1RB---_1RC---_0RD---_1LD1RE_---1LF_0LF" \
  --artifact-name raw124-0lf-parent-frontier-source-audit \
  "${provenance[@]}" \
  im-results/agent2-tnf-raw124/Raw124ZeroLFParentFrontier.lean \
  2>&1 | tee /tmp/frontier.log
if grep -Eq 'sorryAx|native_decide' /tmp/frontier.log; then exit 1; fi
python im-results/agent4-raw109/audit_axioms.py \
  /tmp/frontier.log BB6.Agent2Raw124ZeroLFParentFrontier.parent_cut
git rev-parse HEAD > /tmp/frontier-closure/SOURCE_COMMIT
cp /tmp/frontier.log /tmp/frontier-closure/audit.log
;;
raw124-1lb-residual-pumps-compile-explicit-raw124-1lb-residual-nonhalting-certificates)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
mkdir -p /tmp/raw124-1lb-residual-pumps
python tools/lean_compile_closure.py --workdir /tmp/raw124-1lb-residual-pumps/closure --jobs 4 --manifest /tmp/raw124-1lb-residual-pumps/manifest.json --theorem BB6.Agent2Raw124OneLB2083.never_source im-results/agent2-tnf-raw124/Raw124OneLB2083.lean | tee /tmp/raw124-1lb-residual-pumps/audit.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw124-1lb-residual-pumps/audit.log BB6.Agent2Raw124OneLB2083.never_source
python tools/lean_compile_closure.py --workdir /tmp/raw124-1lb-residual-pumps/closure937 --jobs 4 --precompiled-manifest /tmp/raw124-1lb-residual-pumps/manifest.json --precompiled-dir /tmp/raw124-1lb-residual-pumps/closure --manifest /tmp/raw124-1lb-residual-pumps/manifest937.json --theorem BB6.Agent2Raw124OneLB937.never_source im-results/agent2-tnf-raw124/Raw124OneLB937.lean | tee /tmp/raw124-1lb-residual-pumps/audit937.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw124-1lb-residual-pumps/audit937.log BB6.Agent2Raw124OneLB937.never_source
python tools/lean_compile_closure.py --workdir /tmp/raw124-1lb-residual-pumps/closure980 --jobs 4 --precompiled-manifest /tmp/raw124-1lb-residual-pumps/manifest.json --precompiled-dir /tmp/raw124-1lb-residual-pumps/closure --manifest /tmp/raw124-1lb-residual-pumps/manifest980.json --theorem BB6.Agent2Raw124OneLB980.never_source im-results/agent2-tnf-raw124/Raw124OneLB980.lean | tee /tmp/raw124-1lb-residual-pumps/audit980.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw124-1lb-residual-pumps/audit980.log BB6.Agent2Raw124OneLB980.never_source
D=im-results/agent2-tnf-raw124
W=/tmp/raw124-1lb-residual-pumps
python "$D/generate_1lb_wide.py" --out "$D/wide-generated"
for leaf in 207 209 212 217 711; do
  THM="BB6.Agent2Raw124OneLBWide.M$leaf.never"
  python tools/lean_compile_closure.py --workdir "$W/closure$leaf" --jobs 4 --manifest "$W/manifest$leaf.json" --theorem "$THM" --provenance-input "$D/generate_1lb_wide.py" "$D/wide-generated/Raw124OneLBWide$leaf.lean" | tee "$W/audit$leaf.log"
  python im-results/agent4-raw109/audit_axioms.py "$W/audit$leaf.log" "$THM"
done
;;
check-prove-raw124-branch-bound-is-below-champion-score)
shift
set -euo pipefail
work="$PWD/.tmp/a2-raw124-champion-bound"
mkdir -p "$work/imports"
export BB6_CHAMPION_WORK="$work"
python3 - <<'PY'
import base64, io, lzma, os, pathlib, tarfile
root = pathlib.Path(os.environ["BB6_CHAMPION_WORK"]) / "imports"
p = pathlib.Path("im-results/agent42-champion-terminal")
with tarfile.open(fileobj=io.BytesIO(base64.b64decode((p/"TerminalProofs.tar.xz.b64").read_text())), mode="r:xz") as archive:
    member = next(m for m in archive.getmembers() if pathlib.PurePosixPath(m.name).name == "TerminalFinish.lean")
    (root/"TerminalFinish.lean").write_bytes(archive.extractfile(member).read())
(root/"TerminalLeft.lean").write_bytes(lzma.decompress(base64.b64decode((p/"TerminalLeftExact.lean.xz.b64").read_text())))
q = pathlib.Path("im-results/agent13-coverage/BB6Coverage.lean.xz.b64")
(root/"BB6Coverage.lean").write_bytes(lzma.decompress(base64.b64decode(q.read_text())))
PY
printf '%s  %s\n' fbe453c5c170029885ba328bfdd9262600f918a8ce2371c60ecbb843897fd6bd "$work/imports/BB6Coverage.lean" | sha256sum -c -
printf '%s  %s\n' 12329036c66c3846f9261167b8f9aebd1778d9b6ea6044309956c2fa0b3e49b7 "$work/imports/TerminalFinish.lean" | sha256sum -c -
printf '%s  %s\n' 1bce2075fc4e0cd7d740fb71b3796088b190ddb6766e04640d992dadd1b650ff "$work/imports/TerminalLeft.lean" | sha256sum -c -
python tools/lean_compile_closure.py \
  im-results/agent2-tnf-raw124/Raw124ChampionBound.lean \
  --override TerminalBridge=im-results/agent42-champion-terminal/TerminalBridge.lean \
  --override OuterLCIncPrelude=im-results/agent8-counted-reset/OuterLCIncPrelude.lean \
  --override M0OddResidueSeven=im-results/agent41-m0-n16r7/M0OddResidueSeven.lean \
  --override M0EvenEightValuationEncoding=im-results/agent48-counted-inc0/M0EvenEightValuationEncoding.lean \
  --override M2EvenResidueTwo=im-results/agent42-champion-terminal/M2EvenResidueTwo.lean \
  --workdir "$work/build" --jobs 4 | tee "$work/compile.log"
if grep -Eq 'sorryAx|native_decide' "$work/compile.log"; then exit 1; fi
;;
check-source-check-canonical-reductions-carry-returns-and-12-19-far-proofs)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
D=im-results/agent49-raw10-box27
W=/tmp/raw10-box27-d12-reduction
mkdir -p "$W/generated"
for part in '' 03 22 23 24; do
  python "$D/generate_slice${part}.py"
done
python "$D/generate_12v19_counters.py" "$W/generated/Box27D12V19Counters.lean"
python "$D/generate_12v19_first_far.py" --output "$W/generated/Box27D12V19FirstFAR.lean" 2>&1 | tee "$W/first-far-discovery.log"
cmp "$D/Box27D12V19FirstFAR.lean" "$W/generated/Box27D12V19FirstFAR.lean"
cp im-results/agent48-box27-nested-counter/Box27NestedCounter.lean "$W/generated/Box27NestedCounter.lean"
python tools/lean_compile_closure.py --workdir "$W/closure" --source-root "$W/generated" --jobs 4 --manifest "$W/closure/manifest.json" --precompiled-manifest "$W/old/closure/manifest.json" --precompiled-dir "$W/old/closure" --provenance-input "$D/generate_12v19_first_far.py" --provenance-input "$D/Box27D12V19FirstFAR.lean" --provenance-input "im-results/agent48-box27-nested-counter/Box27NestedCounter.lean" "$D/Box27CanonicalD12Reduction.lean" "$W/generated/Box27D12V19Counters.lean" "$W/generated/Box27D12V19FirstFAR.lean" "$W/generated/Box27NestedCounter.lean" 2>&1 | tee "$W/lean.log"
python im-results/agent4-raw109/audit_axioms.py "$W/lean.log" BB6.Agent49.Box27CanonicalD12Reduction.cover_iff_remaining BB6.Agent49.Box27CanonicalD12Reduction.cover_iff_remaining123 BB6.Agent49.Box27CanonicalD12Reduction.cover_iff_remaining121
for i in 0 1 2 3 4; do
  python im-results/agent4-raw109/audit_axioms.py "$W/lean.log" BB6.Agent49.Box27D12V19Counters.R$i.never
done
for i in 0 1 2 3; do
  python im-results/agent4-raw109/audit_axioms.py "$W/lean.log" BB6.Agent49.Box27D12V19Counters.Q$i.never
done
python im-results/agent4-raw109/audit_axioms.py "$W/lean.log" BB6.Agent49.Box27D12V19FirstFAR.checked BB6.Agent49.Box27D12V19FirstFAR.never
python im-results/agent4-raw109/audit_axioms.py "$W/lean.log" BB6.Agent48Box27Nested.advance BB6.Agent48Box27Nested.never
;;
check-check-exact-raw10-rectangle-6-sparse-tree-coverage)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
D=im-results/agent49-raw10-box6
root="$PWD"
W="$D/generated"
mkdir -p "$W"
tar -xzf "$D/source.tar.gz" -C "$W"
tar -xJf "$D/proof-source.tar.xz" -C "$W"
python "$D/fix_emitter.py" "$W/emit_box6.py"
(cd "$W"; python3 search.py; python3 ngram.py; python3 emit_box6.py . "$root/im-results/agent13-block-far/generate.py")
python tools/lean_compile_closure.py --workdir /tmp/a49-box6-proof --jobs 2 "$W/Box6SourceConsumer.lean" | tee /tmp/a49-box6-proof.log
if grep -Eq 'sorryAx|native_decide' /tmp/a49-box6-proof.log; then exit 1; fi
for thm in \
  BB6.Agent49Box6.treeCheck_sound \
  BB6.Agent49Box6.base_ordinary \
  BB6.Agent49Box6.ordinary_weighted \
  BB6.Agent49Box6.externalCheck_sound \
  BB6.Agent49Box6.box6_ordinary \
  BB6.Agent49Box6.box6_weighted \
  BB6.Agent49Box6.raw10_box6_closed \
  BB6.Agent49Box6.residual_without_box6; do
  python im-results/agent4-raw109/audit_axioms.py /tmp/a49-box6-proof.log "$thm"
done
python tools/lean_compile_closure.py --manifest-only \
  --workdir /tmp/a49-box6-proof \
  --artifact-dir /tmp/a49-box6-proof \
  --manifest /tmp/a49-box6-proof/manifest.json \
  --source-root "$W" \
  --label "Raw10 base34 box6 original-source weighted Cover" \
  --theorem BB6.Agent49Box6.raw10_box6_closed \
  --weighted-bound 75 \
  --artifact-name raw10-box6-source-closure \
  --provenance-input "$D/source.tar.gz" \
  --provenance-input "$D/proof-source.tar.xz" \
  --provenance-input "$D/fix_emitter.py" \
  --provenance-input im-results/agent13-block-far/generate.py \
  --provenance-input im-results/agent13-coverage/unpack.py \
  --provenance-input im-results/agent4-raw109/audit_axioms.py \
  --provenance-input tools/lean_compile_closure.py \
  "$W/Box6SourceConsumer.lean"
;;
raw10hardrootr1-compile-raw10-combined-consumer-and-r1-leaf-adapter)
shift
set -euo pipefail
mkdir -p .tmp/r1src .tmp/r1work
find .tmp/r1-artifact -name 'Box8F0*Packed.lean' -o -name 'Box8F0*Proof.lean' | while read -r f; do cp "$f" .tmp/r1src/; done
mapfile -t roots < <(find .tmp/r1src -name 'Box8F0*Proof.lean' -print | sort)
test "${#roots[@]}" -eq 20
python tools/lean_compile_closure.py "${roots[@]}" \
  im-results/agent17-raw10-box-far-search/Raw10BoxCombinedConsumer.lean \
  im-results/agent50-weighted-tnf-pilot/Raw10HardRootR1Adapter.lean \
  --workdir .tmp/r1work --source-root .tmp/r1src --jobs 4 \
  --manifest .tmp/r1work/manifest.json 2>&1 | tee /tmp/raw10-r1-adapter.log
if grep -Eq 'sorryAx|native_decide' /tmp/raw10-r1-adapter.log; then
  echo "Forbidden proof placeholder or native_decide in raw10 r1 adapter" >&2
  exit 1
fi
python3 - <<'PY'
import json, pathlib, re
log = pathlib.Path("/tmp/raw10-r1-adapter.log").read_text()
required = [
  "BB6.Agent50Raw10HardRootR1Adapter.oneHaltLeafCover",
  "BB6.Agent50Raw10HardRootR1Adapter.r1LeafCoverOfNever",
  "BB6.Agent50Raw10HardRootR1Adapter.r1Leaf_box24_contains",
  "BB6.Agent50Raw10HardRootR1Adapter.r1Leaf_fits_box24",
  "BB6.Agent50Raw10HardRootR1Adapter.r1Leaf_parent",
  "BB6.Agent50Raw10HardRootR1Adapter.raw10CoverWithR1",
]
profiles = {
  name: {x.strip() for x in axioms.split(",") if x.strip()}
  for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in required:
  if name not in profiles:
    raise SystemExit("missing axiom profile: " + name)
  bad = profiles[name] - allowed
  if bad:
    raise SystemExit(name + ": unexpected axioms " + json.dumps(sorted(bad)))
print(json.dumps({name: sorted(profiles[name]) for name in required}, indent=2))
PY
;;
check-generate-and-source-check-complete-raw10-box27-d0-12-selected-d1-child)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
D=im-results/agent49-raw10-box27
case "$RAW_ID" in 3|4|17|18|20) V="$RAW_ID";; *) V=20;; esac
printf -v VV '%02d' "$V"
MOD="Box27Orbit12V$VV"
W=/tmp/raw10-box27-child12v20
mkdir -p "$W/generated"
BOUND=255
EXTRA=()
if [ "$V" = 3 ]; then BOUND=423; EXTRA=(--synthesize); fi
if [ "$V" = 17 ]; then
  BOUND=391
  python "$D/generate_sweep_bank.py" "$W/generated"
fi
for part in '' 03 22 23 24; do
  python "$D/generate_slice${part}.py"
done
python "$D/generate_orbit_child.py" 12 7 "$V" "$W/generated" "${EXTRA[@]}" 2>&1 | tee "$W/discovery.log"
python "$D/compact_join.py" "$W/generated/${MOD}Source.lean"
python tools/lean_compile_closure.py --workdir "$W/closure" --source-root "$W/generated" --jobs 4 --manifest "$W/closure/manifest.json" --theorem BB6.Agent49.${MOD}.source_bound --parent-table "8,-1,11,-1,13,13,12,$V,-1,-1,-1,-1" --weighted-bound "$BOUND" --artifact-name raw10-box27-child12v$VV --provenance-input "$D/generate_orbit_child.py" --provenance-input "$D/Box27ReturnBank.lean" --provenance-input "$D/PUMP-ROWS.txt" "$W/generated/${MOD}Source.lean" 2>&1 | tee "$W/lean.log"
if [ "$V" = 3 ]; then
  python im-results/agent4-raw109/audit_axioms.py "$W/lean.log" BB6.Agent49.${MOD}Bank.knownGood
fi
if [ "$V" = 17 ]; then
  python im-results/agent4-raw109/audit_axioms.py "$W/lean.log" BB6.Agent49.Box27D12V17Bank.knownGood
fi
python im-results/agent4-raw109/audit_axioms.py "$W/lean.log" BB6.Agent49.${MOD}.bound BB6.Agent49.${MOD}.source_bound BB6.Agent49.Box27ReturnBank.knownGood BB6Coverage.Agent31Pump.Counter0011.never BB6Coverage.Agent31Pump.Counter0178.never BB6Coverage.Agent31Pump.Counter0383.never BB6.Agent49.Box27D14V18Alternating.never BB6.Agent49.Box27D12V20Alternating.never BB6.Agent49.Box27D12V20Sweeps.never BB6.Agent49.Box27D12V20Sweeps.neverThird
;;
raw10box8certcompile-flatten-generated-lean-modules-and-compile-all-20-proof-roots)
shift
set -euo pipefail
mkdir -p .tmp/box8src .tmp/box8work
find .tmp/box8-artifact -name 'Box8F0*Packed.lean' -o -name 'Box8F0*Proof.lean' | while read -r f; do cp "$f" .tmp/box8src/; done
mapfile -t roots < <(find .tmp/box8src -name 'Box8F0*Proof.lean' -print | sort)
test "${#roots[@]}" -eq 20
python tools/lean_compile_closure.py "${roots[@]}" --workdir .tmp/box8work --source-root .tmp/box8src --jobs 4 --manifest .tmp/box8work/manifest.json 2>&1 | tee /tmp/a50-box8-compile.log
if grep -Eq 'sorryAx|native_decide' /tmp/a50-box8-compile.log; then
  echo 'Forbidden axiom/proof primitive in generated BlockFAR certificates' >&2
  exit 1
fi
python3 - <<'PY'
import json, re, pathlib
log = pathlib.Path("/tmp/a50-box8-compile.log").read_text()
profiles = {}
for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
    profiles[name] = {x.strip() for x in raw.split(",") if x.strip()}
codes = [1,2,3,4,5,6,7,8,9,11,13,14,15,16,17,18,19,20,21,23]
required = [f"BB6BlockFAR.Box8F0{code:02d}.never" for code in codes]
missing = [name for name in required if name not in profiles]
if missing:
    raise SystemExit("missing axiom profiles: " + ", ".join(missing))
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = {name: sorted(profiles[name] - allowed) for name in required if profiles[name] - allowed}
if bad:
    raise SystemExit("unexpected theorem axioms: " + json.dumps(bad, sort_keys=True))
pathlib.Path(".tmp/box8work/axiom-profiles.json").write_text(
    json.dumps({name: sorted(profiles[name]) for name in required}, indent=2, sort_keys=True) + "\n"
)
print(json.dumps({"compiled_nonhalting_certificates": len(required), "axiom_profiles": len(required), "bad_profiles": bad}))
PY
;;
check-certify-eleven-more-d17v22-macro-machines)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
W=/tmp/raw10-box33-d17v22-prefix
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent13.Box33D17V22M0.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M9.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M17.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M18.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M21.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M22.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M25.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M26.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M27.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M28.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixFamily.M31.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixExtra.M29.compatible_never --theorem BB6.Agent13.Box33D17V22PrefixExtra.M30.compatible_never im-results/agent13-raw10-box33/Box33D17V22PrefixAudit.lean | tee "$W.log"
python im-results/agent4-raw109/audit_axioms.py "$W.log" BB6.Agent13.Box33D17V22M0.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M9.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M17.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M18.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M21.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M22.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M25.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M26.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M27.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M28.compatible_never BB6.Agent13.Box33D17V22PrefixFamily.M31.compatible_never BB6.Agent13.Box33D17V22PrefixExtra.M29.compatible_never BB6.Agent13.Box33D17V22PrefixExtra.M30.compatible_never
;;
check-compile-refined-box6-source-subset-probe-against-box5-7-dependency-cut)
shift
set -euo pipefail
D=im-results/agent49-raw10-box6
W="$D/generated"
BASE5=$(find /tmp/raw10-box5-base -name manifest.json -printf '%h\n' | head -n1)
test -f "$BASE5/manifest.json"
python tools/lean_compile_closure.py \
  --workdir /tmp/a49-raw10-box6-probe \
  --jobs 2 \
  --source-root "$BASE5" \
  --source-root "$W" \
  --precompiled-manifest "$BASE5/manifest.json" \
  --precompiled-dir "$BASE5" \
  --artifact-dir /tmp/a49-raw10-box6-probe \
  --manifest /tmp/a49-raw10-box6-probe/manifest.json \
  --compare-manifest /tmp/a49-box6-proof/manifest.json \
  --label "Raw10 refined Box6 cut: 30/28 open boxes and conditional parent Covers" \
  --artifact-name raw10-box6-refined-parent-cut \
  --theorem BB6.Agent49Raw10RefinedBox6.parentCover30 \
  --weighted-bound 7014 \
  --provenance-input "$D/source.tar.gz" \
  --provenance-input "$D/proof-source.tar.xz" \
  --provenance-input "$D/fix_emitter.py" \
  --provenance-input tools/lean_compile_closure.py \
  --provenance-input im-results/agent49-raw10-refined-cut/Raw10RefinedBox6.lean \
  im-results/agent49-raw10-refined-cut/Raw10RefinedBox6Probe.lean \
  im-results/agent49-raw10-refined-cut/Raw10RefinedBox6.lean | tee /tmp/a49-raw10-box6-probe.log
python im-results/agent4-raw109/audit_axioms.py /tmp/a49-raw10-box6-probe.log BB6.Agent49Raw10RefinedBox6.parentCover30
python im-results/agent4-raw109/audit_axioms.py /tmp/a49-raw10-box6-probe.log BB6.Agent49Raw10RefinedBox6.parentCover28
if grep -Eq 'sorryAx|native_decide' /tmp/a49-raw10-box6-probe.log; then exit 1; fi
;;
check-generate-and-check-complete-raw54-e0-1ra-child)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent8-raw54/generate_oneRA.py
D=im-results/agent8-raw54
W=/tmp/raw54-onera-complete
P=/tmp/raw54-rf-reuse/raw54-rf-complete
test -f "$P/manifest.json"
python tools/lean_compile_closure.py --workdir "$W" --jobs 2 --manifest "$W/manifest.json" --precompiled-manifest "$P/manifest.json" --precompiled-dir "$P" --theorem BB6.Agent8Raw54.OneRA.cover --parent-table '1RB---_1RC---_0RD---_1LD0LE_1RA0LE_------' --weighted-bound 39447 --artifact-name raw54-onera-complete-certified --provenance-input "$D/generate_oneRA.py" --provenance-input "$D/generate_rf_run_quotients.py" --provenance-input "$D/oneRA-ledger.txt" --provenance-input "$D/generate_oneRA_counter.py" --provenance-input "$D/generate_oneRA_growth.py" --provenance-input "$D/generate_oneRA_late.py" --provenance-input "$D/repair_oneRA_late.py" --provenance-input "$D/generate_oneRA_pair.py" --provenance-input "$D/generate_augmented_runs.py" --provenance-input "$D/generate_digit_sections.py" --provenance-input im-results/agent32-raw59/quotient_search.py --provenance-input "$D/generate_ra.py" --provenance-input im-results/agent32-raw59/emit_mask.py --provenance-input im-results/agent47-raw111-cut/emit_sparse.py --provenance-input im-results/agent47-raw111-cut/ngram_sparse.cpp --provenance-input "$D/bank.txt" --provenance-input im-results/agent47-raw112-cut/enumerate_fast.cpp --provenance-input im-results/agent8-tnf-six/bank.cpp "$D/Raw54OneRACut.lean" 2>&1 | tee /tmp/raw54-onera-complete.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw54-onera-complete.log BB6.Agent8Raw54.OneRA.cover BB6.Agent8Raw54.OneRA.exact_threshold
;;
raw124-0lf-growth-probe-reconstruct-original-source-and-compile-raw124-block-growth-probes)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python tools/lean_compile_closure.py --workdir /tmp/a2-raw124-0lf-growth --jobs 4 im-results/agent2-tnf-raw124/Raw124ZeroLFProbe.lean | tee /tmp/a2-raw124-0lf-growth.log
if grep -Eq 'sorryAx|native_decide' /tmp/a2-raw124-0lf-growth.log; then
  echo "Forbidden proof placeholder or native_decide in raw124 block-growth closure" >&2
  exit 1
fi
python3 - <<'PY'
import pathlib, re
log = pathlib.Path("/tmp/a2-raw124-0lf-growth.log").read_text()
profiles = {
    name.rsplit(".", 1)[-1]: {x.strip() for x in axioms.split(",") if x.strip()}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
}
for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
    profiles[name.rsplit(".", 1)[-1]] = set()
allowed = {"propext", "Classical.choice", "Quot.sound"}
required = ("never1539", "never1547", "control1539", "control1547",
            "noTransferHard0", "noTransferHard1", "noTransferHard2",
            "noTransferHard3", "noTransferHard4")
for name in required:
    if name not in profiles:
        raise SystemExit("missing axiom profile: " + name)
    bad = profiles[name] - allowed
    if bad:
        raise SystemExit(name + ": unexpected axioms " + repr(sorted(bad)))
print({name: sorted(profiles[name]) for name in ("never1539", "never1547")})
PY
;;
raw60-complete-children-generate-and-source-check-exact-child-with-bounded-tree-shards)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
D=im-results/agent1-raw60
case "$CHILD" in
  0RC) BOUND=376;; 0RE) BOUND=719;; 0LD) BOUND=176;;
  0RF) BOUND=1175;; 0LB) BOUND=258;; 1LA) BOUND=178;;
  1LB) BOUND=620;; 1LC) BOUND=253;; 1RF) BOUND=276;;
  0LC) BOUND=251;; 0LF) BOUND=802;; 1LF) BOUND=1175;;
  1RE) BOUND=211;; *) exit 2;;
esac
case "$CHILD" in
  0LC) python "$D/generate_0lc.py"; SPEC="$D/spec-0LC.json";;
  0LF) python "$D/generate_0lf_audit.py"; SPEC="$D/0lf-frontier.json";;
  1LF) python "$D/generate_1lf_compact_all.py"; SPEC="$D/spec-1LF.json";;
  1RE) python "$D/generate_compact.py" 1RE; SPEC="$D/spec-1RE.json";;
  *) python "$D/generate.py" "$CHILD"; SPEC="$D/specs.json";;
esac
W=/tmp/raw60-complete
ROOT="$D/Raw60A${CHILD}Data.lean"
THEOREM="BB6.Agent1Raw60A${CHILD}.all_closed"
grep -F "theorem all_closed" "$ROOT"
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 \
  --manifest "$W/manifest.json" --label "raw60-complete-$CHILD" \
  --artifact-name "raw60-complete-$CHILD" --theorem "$THEOREM" \
  --parent-table "1RB${CHILD}_1RC---_0RD---_1LD1RE_---1RA_------" \
  --weighted-bound "$BOUND" --provenance-input "$SPEC" \
  "$ROOT" | tee /tmp/raw60-complete.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw60-complete.log "$THEOREM"
cp /tmp/raw60-complete.log "$W/audit.log"
;;
raw124-0la-seal-seal-the-exact-70-retained-tables-without-rebuilding-the-accepted-cut)
shift
set -euo pipefail
D=im-results/agent32-raw124-0le
P=/tmp/raw124-0la-partial
OLD="$P/closure"
G=/tmp/raw124-0la-seal-generated
W=/tmp/raw124-0la-seal-closure
python - <<'PY'
import json
from pathlib import Path
p=Path('/tmp/raw124-0la-partial/generated/Raw124New0LA.remaining')
s=json.loads(Path('im-results/agent32-raw124-0le/0LA-residuals.json').read_text())
r=p.read_text().split()
assert len(r)==70 and set(r)==set(s['tables'].values())
PY
python "$D/seal_0la.py" --out "$G"
overrides=()
while IFS= read -r src; do
  mod="${src#"$OLD"/}"
  mod="${mod%.lean}"
  mod="${mod//\//.}"
  overrides+=(--override "$mod=$src")
done < <(find "$OLD" -type f -name '*.lean' | sort)
python tools/lean_compile_closure.py --source-root "$OLD" --source-root "$G" "${overrides[@]}" --workdir "$W" --jobs 2 --precompiled-manifest "$P/manifest.json" --precompiled-dir "$OLD" --manifest "$W/manifest.json" --theorem BB6.Agent32Raw124ZeroLAComplete.bound_all --parent-table '1RB---_1RC---_0RD---_1LD1RE_---1LF_---0LA' --weighted-bound 5910 --provenance-input "$D/seal_0la.py" --provenance-input "$D/0LA-residuals.json" "$G/Raw124ZeroLAComplete.lean" 2>&1 | tee /tmp/raw124-0la-seal.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw124-0la-seal.log BB6.Agent32Raw124ZeroLAComplete.no_open BB6.Agent32Raw124ZeroLAComplete.bound_all
cp /tmp/raw124-0la-seal.log "$W/audit.log"
git rev-parse HEAD > "$W/SOURCE_COMMIT"
;;
raw124-0lf-0rb-source-generate-and-source-check-the-complete-0lf-0rb-child)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
test "$(git hash-object im-results/agent2-tnf-raw124/Raw124FastAudit.lean)" = "6a6086dd9e41d924606a7ce9b1784d0486f04220"
test "$(git hash-object im-results/agent4-two-sided-automata/TwoSidedAutomata.lean)" = "c04bf81e19d55b3d028c714e628246a4b917f03c"
D=im-results/agent4-raw124-0lf
G=/tmp/a4-raw124-0lf-0rb-generated
W=/tmp/a4-raw124-0lf-0rb-closure
python "$D/generate_0rb.py" "$G"
python tools/lean_compile_closure.py --source-root "$G" --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent4Raw124ZeroLF0RB.bound_all --parent-table "1RB---_1RC---_0RD---_1LD1RE_---1LF_0RB0LF" --weighted-bound 174 --artifact-name raw124-0lf-0rb-source-accepted --provenance-input "$D/generate_0rb.py" --provenance-input "$D/README.md" --provenance-input im-results/agent2-tnf-raw124/fast_partition.cpp --provenance-input im-results/agent11-tnf-raw86/search.cpp --provenance-input im-results/agent2-tnf-raw124/Raw124FastAudit.lean --provenance-input im-results/agent4-two-sided-automata/TwoSidedAutomata.lean "$G/Raw124ZeroLF0RB.lean" 2>&1 | tee /tmp/a4-raw124-0lf-0rb.log
python im-results/agent4-raw109/audit_axioms.py /tmp/a4-raw124-0lf-0rb.log BB6.Agent4Raw124ZeroLF0RB.checkRoot BB6.Agent4Raw124ZeroLF0RB.bound_all
cp /tmp/a4-raw124-0lf-0rb.log "$W/audit.log"
git rev-parse HEAD > "$W/SOURCE_COMMIT"
;;
raw10domaininspect-extract-and-inspect-the-existing-domain-blockfar-source-package)
shift
set -euo pipefail
WORK=/tmp/a17-domain-source
mkdir -p "$WORK"
tar -xJf im-results/agent49-domain-blockfar/domain-source.tar.xz -C "$WORK"
echo "=== FILES ==="
find "$WORK" -maxdepth 2 -type f -printf '%P %s bytes\n' | sort
echo "=== BUILD SCRIPT SIGNATURES ==="
python - "$WORK/build_box7.py" <<'PY'
import ast, pathlib, sys
p=pathlib.Path(sys.argv[1]); s=p.read_text()
print(f"build_box7.py: {len(s.splitlines())} lines")
tree=ast.parse(s)
for n in tree.body:
    if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef)):
        args=", ".join(a.arg for a in getattr(n,"args",ast.arguments([],[],None,[],[],None,[])).args)
        print(f"{n.lineno}-{n.end_lineno}: {type(n).__name__} {n.name}({args})")
PY
echo "=== GENERIC DOMAIN GENERATOR ==="
nl -ba "$WORK/generate_domain.py" | sed -n '1,420p'
echo "=== BOX7 SEARCH AND GROUPING DRIVERS ==="
for f in box7.py group_box7.py; do
  echo "--- $f ($(wc -l < "$WORK/$f") lines) ---"
  nl -ba "$WORK/$f"
done
echo "=== DOMAIN PROOF AND ONE-HALT NORMALIZATION ==="
for f in DomainBlockFAR.lean DomainBlockFARBridge.lean BoxOneHalt.lean BoxCodes.lean Box7Base.lean; do
  echo "--- $f ($(wc -l < "$WORK/$f") lines) ---"
  nl -ba "$WORK/$f"
done
echo "=== BOX7 COVER THEOREMS ==="
nl -ba "$WORK/Box7Cover.lean" | sed -n '1,220p'
;;
f412-tree-a1-verify-complete-or-explicitly-conditional-f412-subtree)
shift
set -euo pipefail
if [ "$TARGET" = weighted-tnf-f412-tree-f1 ]; then
  prefix=F1
  case "$LABEL" in 0LA|0LB|0LE|0LF|0RB|0RC|0RE|0RF|1LA|1LB|1LE|1LF|1RA|1RB|1RC|1RD|1RE|1RF) ;; *) exit 2 ;; esac
  case "$LABEL" in
    0LA) code=0 ;;
    0LB) code=1 ;;
    0LE) code=4 ;;
    0LF) code=5 ;;
    0RB) code=7 ;;
    0RC) code=8 ;;
    0RE) code=10 ;;
    0RF) code=11 ;;
    1LA) code=12 ;;
    1LB) code=13 ;;
    1LE) code=16 ;;
    1LF) code=17 ;;
    1RA) code=18 ;;
    1RB) code=19 ;;
    1RC) code=20 ;;
    1RD) code=21 ;;
    1RE) code=22 ;;
    1RF) code=23 ;;
  esac
  (cd im-results/agent26-proof-witness && node generate-f412-tree-f1.cjs "$code")
else
  prefix=A1
  case "$LABEL" in 0LC|0LD|0LE|0LF|0RD|0RE|1LA|1LC|1LD|1LE|1LF|1RA|1RD|1RE|1RF) ;; *) exit 2 ;; esac
fi
root=im-results/agent26-proof-witness
work=/tmp/a26-f412-tree
python im-results/agent13-coverage/unpack.py
python tools/lean_compile_closure.py --workdir "$work" --jobs 4 "$root/F412Tree${prefix}$LABEL.lean" | tee "$work.log"
theorem=parent_sound
if grep -q 'theorem parent_disposition' "$root/F412Tree${prefix}$LABEL.lean"; then
  theorem=parent_disposition
fi
python im-results/agent4-raw109/audit_axioms.py "$work.log" "BB6.Agent26F412Tree${prefix}${LABEL}.$theorem"
;;
raw124-0la-deep-lift-deepen-residual-trees-to-the-canonical-champion-bound-and-source-check)
shift
set -euo pipefail
D=im-results/agent2-tnf-raw124
P=/tmp/raw124-0la-partial
OLD="$P/closure"
REMAINING="$P/generated/Raw124New0LA.remaining"
DEEP=/tmp/raw124-0la-deep
G=/tmp/raw124-0la-deep-generated
W=/tmp/raw124-0la-deep-closure
python im-results/agent4-raw124-0la/deep_replay.py "$REMAINING" --out "$DEEP" --cap 6766859 --lookback 32 --workers 2
python im-results/agent4-raw124-0la/replay_fast_cut_deep.py "$D/sibling-0LA.spec.b64" --out "$G" --bound 6766859 --deep-json "$DEEP/deep.json"
overrides=()
while IFS= read -r src; do
  mod="${src#"$G"/}"
  mod="${mod%.lean}"
  mod="${mod//\//.}"
  overrides+=(--override "$mod=$src")
done < <(find "$G" -type f -name '*.lean' ! -name 'Raw124New0LACut.lean' | sort)
python tools/lean_compile_closure.py --source-root "$OLD" --source-root "$G" "${overrides[@]}" --workdir "$W" --jobs 2 --precompiled-manifest "$P/manifest.json" --precompiled-dir "$OLD" --manifest "$W/manifest.json" --theorem BB6.Agent2Raw124New0LA.branch_sound --parent-table '1RB---_1RC---_0RD---_1LD1RE_---1LF_---0LA' --weighted-bound 6766859 "$G/Raw124New0LACut.lean" 2>&1 | tee /tmp/raw124-0la-deep.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw124-0la-deep.log BB6.Agent2Raw124New0LA.branch_sound BB6.Agent2Raw124New0LA.residual_count
cp /tmp/raw124-0la-deep.log "$W/audit.log"
git rev-parse HEAD > "$W/SOURCE_COMMIT"
;;
check-check-the-sweep-fill-rectangle-and-generalized-scan-quotient)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
D=im-results/agent17-raw10-box28
W=/tmp/a17-scan-quotient
python tools/lean_compile_closure.py --workdir "$W" --jobs 3 --manifest "$W/manifest.json" --theorem BB6.Agent17.Box28ScanQuotientSource.rectangle_bound --weighted-bound 38 --parent-table '[8,a,11,?,11,13,18,15,ze,e,zf,f] a,e,f,ze,zf in {4,20,24}' --artifact-name raw10-box28-scan-quotient "$D/Box28SweepFillRectangle.lean" "$D/Box28ScanQuotientSource.lean" 2>&1 | tee /tmp/a17-scan-quotient.log
python im-results/agent4-raw109/audit_axioms.py /tmp/a17-scan-quotient.log BB6.Agent17.Box28SweepFill.never BB6.Agent17.Box28SweepFillSource.from_root BB6.Agent17.Box28SweepFillRectangle.all_checks BB6.Agent17.Box28SweepFillRectangle.rectangle_bound BB6.Agent17.Box28SweepFillRectangle.max_halts BB6.Agent17.Box28SweepFillRectangle.max_base BB6.Agent17.Box28ScanQuotient.good_check BB6.Agent17.Box28ScanQuotient.never_blank BB6.Agent17.Box28ScanQuotientSource.compatible_never BB6.Agent17.Box28ScanQuotientSource.all_checks BB6.Agent17.Box28ScanQuotientSource.rectangle_bound BB6.Agent17.Box28ScanQuotientSource.max_halts BB6.Agent17.Box28ScanQuotientSource.max_base BB6.Agent17.Box28ScanQuotientSource.core_count BB6.Agent17.Box28ScanQuotientSource.recurrent_count BB6.Agent17.Box28ScanQuotientSource.score_histogram
cp /tmp/a17-scan-quotient.log "$W/lean.log"
;;
raw55-re-complete-reconstruct-and-source-check-raw55-e1-0re-complete-audit)
shift
set -euo pipefail
root=im-results/agent9-raw55-re
work=/tmp/a9-raw55-re
python im-results/agent13-coverage/unpack.py
python im-results/agent25-raw55/generate.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python "$root/generate.py"
python tools/lean_compile_closure.py --workdir "$work" --jobs 4 \
  --manifest "$work/manifest.json" --label raw55-re-complete \
  --theorem BB6.Agent9Raw55REAudit.all_re --weighted-bound 7014 \
  --artifact-name raw55-re-complete-proof \
  --provenance-input "$root/generate.py" \
  --provenance-input "$root/far_seeds.txt" \
  --provenance-input "$root/sweep_recipes.jsonl" \
  --provenance-input im-results/agent2-tnf-raw124/fast_partition.cpp \
  --provenance-input im-results/agent19-raw40-cut/farbank.cpp \
  "$root/generated-re/Raw55REData.lean" 2>&1 | tee /tmp/a9-raw55-re.log
python im-results/agent4-raw109/audit_axioms.py /tmp/a9-raw55-re.log \
  BB6.Agent9Raw55RE.never BB6.Agent9Raw55RE.BlockCounter.never \
  BB6.Agent9Raw55RESweeps.M459.never BB6.Agent9Raw55RESweeps.M887.never \
  BB6.Agent9Raw55RESweeps.M892.never BB6.Agent9Raw55REAudit.all_re
cp /tmp/a9-raw55-re.log "$work/audit.log"
;;
raw60-sparse-children-compose-checked-sparse-groups-and-prove-child)
shift
set -euo pipefail
D=im-results/agent1-raw60
U=/tmp/raw60-sparse-union
W=/tmp/raw60-complete
python - "$D/raw60_sparse_plan.json" "$CHILD" <<'PY'
import json,sys
plan=json.load(open(sys.argv[1]))
groups={p["group"]:[p["module"]] for p in plan if p["child"]==sys.argv[2]}
assert groups
json.dump({"artifact_prefix":"raw60-sparse","groups":groups},open("/tmp/sparse-config.json","w"))
PY
python im-results/agent4-raw109/merge_shards.py /tmp/raw60-sparse-downloads "$U" /tmp/sparse-config.json
case "$CHILD" in 1LF) BOUND=1175;; 1RE) BOUND=211;; esac
THEOREM="BB6.Agent1Raw60A${CHILD}.all_closed"
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 \
  --precompiled-manifest "$U/manifest.json" --precompiled-dir "$U" \
  --manifest "$W/manifest.json" --label "raw60-complete-$CHILD" \
  --artifact-name "raw60-complete-$CHILD" --theorem "$THEOREM" \
  --parent-table "1RB${CHILD}_1RC---_0RD---_1LD1RE_---1RA_------" \
  --weighted-bound "$BOUND" --provenance-input "$D/spec-$CHILD.json" \
  "$D/Raw60A${CHILD}Data.lean" | tee /tmp/raw60-complete.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw60-complete.log "$THEOREM"
cp /tmp/raw60-complete.log "$W/audit.log"
;;
check-generate-and-check-complete-raw54-e0-0lf-child)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent8-raw54/generate_zeroLF.py
D=im-results/agent8-raw54
W=/tmp/raw54-zerolf-complete
P=/tmp/raw54-rf-reuse/raw54-rf-complete
test -f "$P/manifest.json"
python tools/lean_compile_closure.py --workdir "$W" --jobs 2 --manifest "$W/manifest.json" --precompiled-manifest "$P/manifest.json" --precompiled-dir "$P" --theorem BB6.Agent8Raw54.ZeroLF.cover --parent-table '1RB---_1RC---_0RD---_1LD0LE_0LF0LE_------' --weighted-bound 1055 --artifact-name raw54-zerolf-complete-certified --provenance-input "$D/generate_zeroLF.py" --provenance-input "$D/generate_zeroLF_growth.py" --provenance-input "$D/generate_zeroLF12.py" --provenance-input "$D/generate_zeroLF_quotients.py" --provenance-input "$D/zeroLF-mut.txt" --provenance-input "$D/zeroLF-ngram.txt" --provenance-input "$D/zeroLF-growth.txt" --provenance-input "$D/zeroLF-run-quotients.txt" --provenance-input "$D/bank.txt" --provenance-input im-results/agent47-raw112-cut/enumerate_fast.cpp --provenance-input im-results/agent8-tnf-six/bank.cpp "$D/Raw54ZeroLFCut.lean" 2>&1 | tee /tmp/raw54-zerolf-complete.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw54-zerolf-complete.log BB6.Agent8Raw54.ZeroLF.cover BB6.Agent8Raw54.ZeroLF.exact_threshold
;;
check-generate-and-check-complete-raw54-e0-0rb-child)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent8-raw54/generate_zeroRB.py
D=im-results/agent8-raw54
W=/tmp/raw54-zerorb-complete
P=/tmp/raw54-rf-reuse/raw54-rf-complete
test -f "$P/manifest.json"
python tools/lean_compile_closure.py --workdir "$W" --jobs 2 --manifest "$W/manifest.json" --precompiled-manifest "$P/manifest.json" --precompiled-dir "$P" --theorem BB6.Agent8Raw54.ZeroRB.cover --parent-table '1RB---_1RC---_0RD---_1LD0LE_0RB0LE_------' --weighted-bound 390 --artifact-name raw54-zerorb-complete-certified --provenance-input "$D/generate_zeroRB.py" --provenance-input "$D/generate_digit_sections.py" --provenance-input "$D/generate_zeroRB_special.py" --provenance-input "$D/zeroRB-far-groups.txt" --provenance-input "$D/generate_ra.py" --provenance-input im-results/agent47-raw111-cut/emit_sparse.py --provenance-input im-results/agent47-raw111-cut/ngram_sparse.cpp --provenance-input "$D/bank.txt" --provenance-input im-results/agent47-raw112-cut/enumerate_fast.cpp --provenance-input im-results/agent8-tnf-six/bank.cpp "$D/Raw54ZeroRBCut.lean" 2>&1 | tee /tmp/raw54-zerorb-complete.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw54-zerorb-complete.log BB6.Agent8Raw54.ZeroRB.cover BB6.Agent8Raw54.ZeroRB.exact_threshold
;;
raw124-0lb-fast-cut-compile-exact-0lb-partial-cut-using-the-accepted-shared-source-core)
shift
set -euo pipefail
D=im-results/agent2-tnf-raw124
W=/tmp/raw124-0lb-cut
OLD=/tmp/raw124-accepted-1lb/closure
mkdir -p "$W/generated"
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python "$D/replay_fast_cut.py" "$D/sibling-0LB.spec.b64" --out "$W/generated"
test "$(wc -l < "$W/generated/Raw124New0LB.remaining")" -eq 3
overrides=()
while IFS= read -r src; do
  mod="${src#"$OLD"/}"
  mod="${mod%.lean}"
  mod="${mod//\//.}"
  overrides+=(--override "$mod=$src")
done < <(find "$OLD" -type f -name '*.lean' | sort)
THEOREM=BB6.Agent2Raw124New0LB.branch_sound
python tools/lean_compile_closure.py --source-root "$OLD" --source-root "$W/generated" "${overrides[@]}" --workdir "$W/closure" --jobs 2 --precompiled-manifest /tmp/raw124-accepted-1lb/manifest.json --precompiled-dir "$OLD" --manifest "$W/manifest.json" --theorem "$THEOREM" --weighted-bound 3006 --parent-table '1RB---_1RC---_0RD---_1LD1RE_---1LF_---0LB' "$W/generated/Raw124New0LBCut.lean" | tee "$W/audit.log"
python im-results/agent4-raw109/audit_axioms.py "$W/audit.log" "$THEOREM" BB6.Agent2Raw124New0LB.residual_count
;;
check-generate-and-check-complete-raw54-e0-0rf-child)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent8-raw54/generate_zeroRF.py
D=im-results/agent8-raw54
W=/tmp/raw54-zerorf-complete
P=/tmp/raw54-rf-reuse/raw54-rf-complete
test -f "$P/manifest.json"
python tools/lean_compile_closure.py --workdir "$W" --jobs 2 --manifest "$W/manifest.json" --precompiled-manifest "$P/manifest.json" --precompiled-dir "$P" --theorem BB6.Agent8Raw54.ZeroRF.cover --parent-table '1RB---_1RC---_0RD---_1LD0LE_0RF0LE_------' --weighted-bound 402 --artifact-name raw54-zerorf-complete-certified --provenance-input "$D/generate_zeroRF.py" --provenance-input "$D/generate_rf_run_quotients.py" --provenance-input "$D/generate_ra.py" --provenance-input im-results/agent32-raw59/emit_mask.py --provenance-input im-results/agent47-raw111-cut/emit_sparse.py --provenance-input im-results/agent47-raw111-cut/ngram_sparse.cpp --provenance-input "$D/bank.txt" --provenance-input im-results/agent47-raw112-cut/enumerate_fast.cpp --provenance-input im-results/agent8-tnf-six/bank.cpp "$D/Raw54ZeroRFCut.lean" 2>&1 | tee /tmp/raw54-zerorf-complete.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw54-zerorf-complete.log BB6.Agent8Raw54.ZeroRF.cover BB6.Agent8Raw54.ZeroRF.exact_threshold
;;
check-check-sharp-49-624-percent-raw10-box27-source-cut)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
W=/tmp/raw10-box27-partial49624
D=im-results/agent49-raw10-box27
for part in '' 03 22 23 24; do
  python "$D/generate_slice${part}.py" || exit 1
done
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent49.Box27Partial49624.exact_weighted --artifact-name raw10-box27-partial49624 --provenance-input "$D/Box27Partial49624.lean" "$D/Box27Partial49624.lean" 2>&1 | tee /tmp/raw10-box27-partial49624.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-partial49624.log BB6.Agent49.Box27D0FastPumps.source_fast_bound BB6.Agent49.Box27D0D1FAR.source_bound BB6.Agent49.Box27D0D1FARExt.source_bound BB6.Agent49.Box27D0E0FAR.source_bound BB6.Agent49.Box27D0D1E0FAR.source_bound BB6.Agent49.Box27D0B1FAR.source_bound BB6.Agent49.Box27D0F0FAR.source_bound BB6.Agent49.Box27D17Parent.exact_weighted BB6.Agent49.Box27Partial39424.exact_weighted BB6.Agent49.Box27Partial49624.oldDisjoint BB6.Agent49.Box27Partial49624.branchDisjoint BB6.Agent49.Box27Partial49624.coveredMass BB6.Agent49.Box27Partial49624.bound255 BB6.Agent49.Box27Partial49624.exact_weighted
cp /tmp/raw10-box27-partial49624.log "$W/lean.log"
;;
check-check-e0-22-box27-except-25-table-counter-cylinder)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
W=/tmp/raw10-box27-slice22
D=im-results/agent49-raw10-box27
python "$D/generate_slice22.py" | tee /tmp/box27-slice22-stats.log
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent49.Box27Slice22.full_exact_weighted --parent-table "8,-1,11,-1,13,13,14,17,22,-1,-1,-1" --weighted-bound 149 --artifact-name raw10-box27-slice22 --provenance-input "$D/generate_slice22.py" "$D/Box27Slice22Source.lean" 2>&1 | tee /tmp/raw10-box27-slice22.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-slice22.log BB6.Agent49.Box27ExceptionalFAR.checked BB6.Agent49.Box27ExceptionalFAR.never BB6.Agent49.Box27Slice22.exceptional_far_table BB6.Agent49.Box27Slice22.exceptional_never BB6.Agent49.Box27Slice22.masked_sound BB6.Agent49.Box27Slice22.excluded_sound BB6.Agent49.Box27Slice22.audit_sound BB6.Agent49.Box27Slice22.bound BB6.Agent49.Box27Slice22.parent_bound BB6.Agent49.Box27Slice22.exact_weighted BB6.Agent49.Box27Slice22.all_bound BB6.Agent49.Box27Slice22.all_parent_bound BB6.Agent49.Box27Slice22.full_exact_weighted
cp /tmp/raw10-box27-slice22.log "$W/lean.log"
cp /tmp/box27-slice22-stats.log "$W/stats.log"
;;
check-check-generalized-box28-carry-entry-gates)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
D=im-results/agent17-raw10-box28
W=/tmp/a17-carry-gates
python tools/lean_compile_closure.py --workdir "$W" --jobs 3 --manifest "$W/manifest.json" "$D/Box28CarryFamilySource.lean" "$D/Box28CarryRectangle.lean" 2>&1 | tee /tmp/a17-carry-gates.log
python im-results/agent4-raw109/audit_axioms.py /tmp/a17-carry-gates.log BB6.Agent17.Box28CarryFamily.never3 BB6.Agent17.Box28CarryFamily.never2 BB6.Agent17.Box28CarryFamilySource.compatible_never BB6.Agent17.Box28CarryGateSource.from3 BB6.Agent17.Box28CarryGateSource.from2 BB6.Agent17.Box28CarryWildcard.gate20_15 BB6.Agent17.Box28CarryWildcard.gate20_24 BB6.Agent17.Box28CarryWildcard.gate24_2 BB6.Agent17.Box28CarryWildcard.gate24_4 BB6.Agent17.Box28CarryWildcard.gate24_15 BB6.Agent17.Box28CarryWildcard.gate24_16 BB6.Agent17.Box28CarryWildcard.gate24_20 BB6.Agent17.Box28CarryWildcard.gate24_23 BB6.Agent17.Box28CarryWildcard.gate24_24 BB6.Agent17.Box28CarryTail01.gate20_4 BB6.Agent17.Box28CarryTail01.gate20_20 BB6.Agent17.Box28CarryPrefix.sourcePrefix BB6.Agent17.Box28CarryRectangle.rectangle_bound BB6.Agent17.Box28CarryRectangle.max_halts BB6.Agent17.Box28CarryRectangle.max_base
cp /tmp/a17-carry-gates.log "$W/lean.log"
;;
raw10-box28-d16-source-emit-and-check-exact-source-slice-if-complete)
shift
set -euo pipefail
D=im-results/agent17-raw10-box28
F=im-results/agent13-block-far
python im-results/agent13-coverage/unpack.py
python "$F/specialize.py" 2 5
for w in 2 3 4 5; do
  sed -e "s/import BlockMacro/import BlockMacro$w/" -e "s/BB6BlockFAR/BB6BlockFAR$w/g" im-results/agent5-q0-held-blockfar/MirrorTransport.lean > "$F/MirrorTransport$w.lean"
done
M="Box28D16V${D1}"
if [ ! -f "/tmp/box28-source/${M}Closure.lean" ]; then
  python "$D/emit.py" --d0 16 --d1 "$D1" --work /tmp/box28-work --out /tmp/box28-source --far /tmp/box28-far
fi
B=$(python -c 'import json; print(max(3640,max(v["late_max_halt"][0] for v in json.load(open("/tmp/box28-work/summary.json")).values())+5))')
ART="raw10-box28-d16-d1-${D1}-source"
python tools/lean_compile_closure.py --workdir /tmp/box28-olean --jobs 2 --source-root /tmp/box28-source --manifest /tmp/box28-olean/manifest.json --theorem "BB6.Agent13.${M}.sourceBound" --weighted-bound "$B" --parent-table "raw10Remainder[28] D0=16 E0=$D1" --artifact-name "$ART" "/tmp/box28-source/${M}Closure.lean" 2>&1 | tee /tmp/box28-audit.log
python im-results/agent4-raw109/audit_axioms.py /tmp/box28-audit.log "BB6.Agent13.${M}.sourceBound"
;;
check-check-d17v23-two-ended-anchored-and-growing-sweep-macro-proofs)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
W=/tmp/raw10-box33-d17v23-macro
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent13.Box33D17V23Exact.M1.compatible_never --theorem BB6.Agent13.Box33D17V23Exact.M2.compatible_never --theorem BB6.Agent13.Box33D17V23Exact.M3.compatible_never --theorem BB6.Agent13.Box33D17V23Anchored.M0.compatible_never --theorem BB6.Agent13.Box33D17V23Anchored.M4.compatible_never --theorem BB6.Agent13.Box33D17V23Anchored.M11.compatible_never --theorem BB6.Agent13.Box33D17V23M20.compatible_never --theorem BB6.Agent13.Box33D17V23Carry.compatible_never --theorem BB6.Agent13.Box33D17V23M21.compatible_never im-results/agent13-raw10-box33/Box33D17V23MacroAudit.lean | tee "$W.log"
python im-results/agent4-raw109/audit_axioms.py "$W.log" BB6.Agent13.Box33D17V23Exact.M1.compatible_never BB6.Agent13.Box33D17V23Exact.M2.compatible_never BB6.Agent13.Box33D17V23Exact.M3.compatible_never BB6.Agent13.Box33D17V23Anchored.M0.compatible_never BB6.Agent13.Box33D17V23Anchored.M4.compatible_never BB6.Agent13.Box33D17V23Anchored.M11.compatible_never BB6.Agent13.Box33D17V23M20.compatible_never BB6.Agent13.Box33D17V23Carry.compatible_never BB6.Agent13.Box33D17V23M21.compatible_never
;;
check-check-sharp-39-424-percent-raw10-box27-cut)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
W=/tmp/raw10-box27-partial39424
D=im-results/agent49-raw10-box27
for part in '' 03 22 23 24; do
  python "$D/generate_slice${part}.py" || exit 1
done
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent49.Box27Partial39424.exact_weighted --artifact-name raw10-box27-partial39424 --provenance-input "$D/generate_slice22.py" --provenance-input "$D/Box27Partial39424.lean" "$D/Box27Partial39424.lean" 2>&1 | tee /tmp/raw10-box27-partial39424.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-partial39424.log BB6.Agent49.Box27ExceptionalFAR.never BB6.Agent49.Box27Slice22.all_bound BB6.Agent49.Box27D0FastPumps.source_fast_bound BB6.Agent49.Box27D0D1FAR.source_bound BB6.Agent49.Box27D0D1FARExt.source_bound BB6.Agent49.Box27D0E0FAR.source_bound BB6.Agent49.Box27D0D1E0FAR.all_checked BB6.Agent49.Box27D0D1E0FAR.source_bound BB6.Agent49.Box27D17Parent.exact_weighted BB6.Agent49.Box27Partial39424.coveredTriples BB6.Agent49.Box27Partial39424.bound255 BB6.Agent49.Box27Partial39424.exact_weighted
cp /tmp/raw10-box27-partial39424.log "$W/lean.log"
;;
check-audit-f412-depth-five-residual-and-actual-raw10-box-graft)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python im-results/agent10-tnf-raw87/generate.py
python im-results/agent10-tnf-raw91/generate.py
python im-results/agent10-tnf-multipump/generate.py 66 70 80
python im-results/agent10-tnf-multipump/generate.py 68 72 82
python im-results/agent10-tnf-multipump/generate.py 86 88 92 93 97 98 100 101 102 104
(cd im-results/agent26-proof-witness && node generate-f412-tree-f1.cjs 1 13 19)
python tools/lean_compile_closure.py --workdir /tmp/a26-f412-depth5-box --jobs 3 im-results/agent26-proof-witness/F412TreeDepth5BoxGraft.lean | tee /tmp/a26-f412-depth5-box.log
python im-results/agent4-raw109/audit_axioms.py /tmp/a26-f412-depth5-box.log BB6.Agent26F412F1Reduction.fResidualSound104Leaf BB6.Agent26F412F1Reduction.fRemaining104_length BB6.Agent26F412F1Box.fShort111Tables_sound BB6.Agent26F412F1Box.raw10Short111Remainder_exact BB6.Agent26F412F1Box.raw10CoverWithF412Short111 BB6.Agent26F412F1Box.raw10Short112Remainder_exact BB6.Agent26F412F1Box.raw10CoverWithF412Short112Leaf
;;
raw55-siblings-reconstruct-and-source-check-complete-branch)
shift
set -euo pipefail
root=im-results/agent9-raw55-re
work=/tmp/a9-raw55-sibling
python im-results/agent13-coverage/unpack.py
python im-results/agent25-raw55/generate.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
python "$root/generate_siblings.py" "$TAG"
spec="$root/siblings.json"
if [ "$TAG" = RC ]; then spec="$root/rc_candidate.json"; fi
if [ "$TAG" = RA ]; then spec="im-results/agent25-raw55/ra_candidate.json"; fi
if [ "$TAG" = LA ]; then spec="$root/la_candidate.json.gz"; fi
if [ "$TAG" = RB1 ]; then spec="$root/rb1_candidate.json.gz"; fi
extra=()
if [ "$TAG" = LA ] || [ "$TAG" = RB1 ]; then
  extra+=(--override FastBiDFA=im-results/agent32-raw59/FastBiDFA.lean --provenance-input im-results/agent25-raw55/exact_label_quotient.cjs --provenance-input im-results/agent25-raw55/replay_bidfa.js --provenance-input im-results/agent25-raw43/discover_abstract.js --provenance-input im-results/agent32-raw59/emit_rungram.py --provenance-input im-results/agent1-ngram/ngram.cpp --provenance-input im-results/agent1-ngram/emit_ngram.py)
fi
if [ "$TAG" = RB ]; then
  spec="im-results/agent25-raw55/rb_candidate.json"
  extra+=(--override FastBiDFA=im-results/agent32-raw59/FastBiDFA.lean --provenance-input im-results/agent25-raw55/exact_label_quotient.cjs --provenance-input im-results/agent25-raw55/replay_bidfa.js --provenance-input im-results/agent25-raw43/discover_abstract.js --provenance-input im-results/agent32-raw59/emit_rungram.py)
fi
jobs=4
# The two largest BiDFA leaves (158, 160) were still compiling when the
# four-worker source gate was terminated; lower concurrency for the retry.
if [ "$TAG" = RB ] || [ "$TAG" = RB1 ]; then jobs=2; fi
python tools/lean_compile_closure.py --workdir "$work" --jobs "$jobs" \
  "${extra[@]}" --manifest "$work/manifest.json" --label "raw55-$DIR-complete" \
  --theorem "BB6.Agent9Raw55${TAG}Audit.all_branch" --weighted-bound "$BOUND" \
  --artifact-name "raw55-$DIR-complete-proof" \
  --provenance-input "$root/generate_siblings.py" \
  --provenance-input "$root/emit_long_last.py" \
  --provenance-input "$spec" \
  --provenance-input im-results/agent2-tnf-raw124/fast_partition.cpp \
  --provenance-input im-results/agent19-raw40-cut/farbank.cpp \
  "$root/generated-$DIR/Raw55${TAG}Data.lean" 2>&1 | tee /tmp/a9-raw55-sibling.log
python im-results/agent4-raw109/audit_axioms.py /tmp/a9-raw55-sibling.log "BB6.Agent9Raw55${TAG}Audit.all_branch"
cp /tmp/a9-raw55-sibling.log "$work/audit.log"
;;
check-verify-agent42-structural-rooted-frontier-and-graft-counts)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
python im-results/agent31-three-hole-tnf/generate_sweeps.py
python im-results/agent31-three-hole-tnf/generate_four_hole.py
export LEAN_PATH=im-results/agent8-coverage-contract:im-results/agent4-coverage-smoke:im-results/agent42-coverage-normal:im-results/agent13-coverage:im-results/agent13-weighted-first-one:im-results/agent6-fresh-glider:im-results/agent7-far:im-results/agent31-three-hole-tnf:im-results/agent50-weighted-tnf-pilot:im-results/agent13-roster-convergence:im-results/agent44-source-roster:im-results/agent47-rooted-tnf:im-results/agent47-r1-sweep:im-results/agent47-r4-counter:im-results/agent48-roster-graft:im-results/agent42-frontier-count
python tools/lean_compile_closure.py --workdir /tmp/a42-frontier-count --jobs 4 im-results/agent42-frontier-count/RootedFrontierCount.lean im-results/agent42-frontier-count/GraftRosterCount.lean | tee /tmp/a42-frontier-count.log
if grep -Eq 'sorryAx|native_decide' /tmp/a42-frontier-count.log; then
  echo "Forbidden proof placeholder or native_decide found in Agent42 frontier count closure" >&2
  exit 1
fi
;;
check-kernel-check-generated-raw10-box33-cylinder)
shift
set -euo pipefail
[[ "$CYLINDER" =~ ^([0-9]+),([0-9]+),([0-9]+)$ ]] || exit 2
d=${BASH_REMATCH[1]}; v=${BASH_REMATCH[2]}; b=${BASH_REMATCH[3]}
D=im-results/agent13-raw10-box33
F=Box33D${d}V${v}
W=/tmp/raw10-box33-cylinder
expected_source_revision="$GITHUB_SHA"
if [[ "$CYLINDER" = '18,3,1000000' ]]; then
  expected_source_revision=6a94374e31cf2d913f406df223bc57214f40d30f
fi
test "$(cat "$D/generated/$F/source-revision.txt")" = "$expected_source_revision" || { echo "Generated source revision mismatch" >&2; exit 1; }
test "$(cat "$D/generated/$F/cylinder.txt")" = "$CYLINDER" || { echo "Generated cylinder mismatch" >&2; exit 1; }
# The accepted artifact contains both the /tmp compile workspace and the
# repository's generated source tree, so upload-artifact preserves their
# paths relative to the common archive root. Locate the manifest inside it.
mapfile -t cache_manifests < <(find /tmp/raw10-box33-precompiled -type f -name manifest.json)
if [ "${#cache_manifests[@]}" -ne 1 ]; then
  printf 'Expected one D17V21 cache manifest, found %s\n' "${#cache_manifests[@]}" >&2
  printf '%s\n' "${cache_manifests[@]}" >&2
  exit 1
fi
CACHE_MANIFEST=${cache_manifests[0]}
CACHE_DIR=$(dirname "$CACHE_MANIFEST")
echo "Using pinned D17V21 cache manifest: $CACHE_MANIFEST"
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --precompiled-manifest "$CACHE_MANIFEST" --precompiled-dir "$CACHE_DIR" --theorem "BB6.Agent13.$F.sourceBound" --parent-table "Box33D0.child $d $v" --weighted-bound "$b" --artifact-name raw10-box33-cylinder --provenance-input "$D/replay_cylinder.py" --provenance-input "$D/replay_direct.py" --provenance-input "$D/pack_shards.py" --provenance-input "$D/auto_run_summary.js" --provenance-input "$D/run_summary_search.js" --provenance-input "$D/emit_run_summary.js" --provenance-input im-results/agent48-raw139-f1-oneLA/autopump.py --provenance-input im-results/agent19-raw40-cut/emit_autopump.py "$D/generated/$F/${F}Closure.lean" | tee /tmp/raw10-box33-cylinder.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box33-cylinder.log "BB6.Agent13.$F.sourceBound"
cp /tmp/raw10-box33-cylinder.log "$W/lean.log"
;;
check-check-sharp-64-52-of-box27-original-source-theorem-and-cylinder-disjointness)
shift
set -euo pipefail
python im-results/agent13-coverage/unpack.py
W=/tmp/raw10-box27-partial6452
D=im-results/agent49-raw10-box27
for part in '' 03 22 23 24; do
  python "$D/generate_slice${part}.py" || exit 1
done
python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent49.Box27Partial6452.exact_weighted --artifact-name raw10-box27-partial6452 --provenance-input "$D/Box27Partial6452.lean" "$D/Box27Partial6452.lean" 2>&1 | tee /tmp/raw10-box27-partial6452.log
python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box27-partial6452.log BB6.Agent49.Box27ResidualB1D1.source_bound BB6.Agent49.Box27ResidualB1E0.source_bound BB6.Agent49.Box27ResidualD1F0.source_bound BB6.Agent49.Box27ResidualE0F0.source_bound BB6.Agent49.Box27Partial5648.exact_weighted BB6.Agent49.Box27Partial6452.newOutsideOld BB6.Agent49.Box27Partial6452.newPairwise BB6.Agent49.Box27Partial6452.newCount BB6.Agent49.Box27Partial6452.totalMass BB6.Agent49.Box27Partial6452.bound255 BB6.Agent49.Box27Partial6452.exact_weighted
cp /tmp/raw10-box27-partial6452.log "$W/lean.log"
;;
check-d18v12-sparse-binary-counter)
 shift
 set -euo pipefail
 W=/tmp/raw10-box33-d18v12-sparse-counter
 python im-results/agent13-coverage/unpack.py
 python tools/lean_compile_closure.py --workdir "$W" --jobs 4 --manifest "$W/manifest.json" --theorem BB6.Agent13.Box33D18V12SparseBinaryCounter.compatible_never_A --artifact-name raw10-box33-d18v12-sparse-counter --provenance-input im-results/agent13-raw10-box33/Box33D18V12SparseBinaryCounter.lean im-results/agent13-raw10-box33/Box33D18V12SparseBinaryCounter.lean 2>&1 | tee /tmp/raw10-box33-d18v12-sparse-counter.log
 python im-results/agent4-raw109/audit_axioms.py /tmp/raw10-box33-d18v12-sparse-counter.log BB6.Agent13.Box33D18V12SparseBinaryCounter.compatible_never_A BB6.Agent13.Box33D18V12SparseBinaryCounter.compatible_never_B
 cp /tmp/raw10-box33-d18v12-sparse-counter.log "$W/lean.log"
 ;;
*) echo "Unknown Agent13 coverage step: ${1:-}" >&2; exit 2 ;;
esac
