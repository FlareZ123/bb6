#!/usr/bin/env python3
"""Optional Raw46 consumer after the actual accepted Canonical34 chain.

Do not dispatch a second Canonical37 replay. Run in the successful Raw42 ->
Raw43 -> Raw49 environment or reconstruct that exact accepted chain from three
independently pinned, digest-checked archives and the authenticated native base.
Requires a completed unconditional Raw46 parent closure. Nothing in this
script authorizes treating the conditional four-premise interface as a Cover.
"""
from __future__ import annotations
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import zipfile
from assemble_packed_parent import (
    download, extract, gh, list_artifacts, prior_graph, require, sha, STANDARD,
)

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
A10=HERE.parent/"agent10-raw42-after-raw47"
A11=HERE.parent/"agent11-raw39"
A25=HERE.parent/"agent25-raw43"
A49=HERE.parent/"agent49-raw49-integration"
from immutable_object_views import hardlink_object, merge_objects, require_space, allocated_inventory
from successor_delta import authenticate_remote_delta, materialize, STAGES

PARENT_THEOREM="BB6.Agent12Raw46.cover"
PARENT_LITERAL="BB6.Agent12Raw46.parent"
PARENT_TABLE="1RB---_1RC---_0RD---_1LD0LC_------_------"
ROOT="Raw46PackedRootComplete"
PRED="BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge"
COND="BB6.Agent12Raw46AfterCanonical34Conditional"
FINAL="BB6.Agent12Raw46Canonical33AfterRaw49"

def load(name,path):
    sys.path.insert(0,str(path.parent))
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def parse_resume(value):
    """Three exact archive identities, in chronological 36/35/34 order."""
    parts = value.split(",")
    require(len(parts) == 3, "Canonical34 resume needs exactly three archive pins")
    result = []
    for part in parts:
        match = re.fullmatch(r"([0-9]+):([0-9]+):([0-9a-f]{64})", part)
        require(match is not None, "malformed run:artifact:sha256 pin")
        run, artifact, digest = match.groups()
        require(int(run) > 0 and int(artifact) > 0, "invalid archive identity")
        result.append((int(run), int(artifact), digest))
    require(len({x[1] for x in result}) == 3, "repeated successor artifact")
    return result


def exact_download(work, artifact, target):
    """Verify the actual ZIP bytes, then delete the archive after extraction."""
    require(not target.exists(), f"refusing stale extraction directory: {target}")
    require_space(work, f"before artifact {artifact['id']} download",
                  reserve_bytes=artifact["size_in_bytes"] + 512 * 1024**2)
    archive = download(work, artifact["id"], artifact["digest"].removeprefix("sha256:"))
    with zipfile.ZipFile(archive) as z:
        expanded = sum(i.file_size for i in z.infolist())
        count = len(z.infolist())
    require_space(work, f"before artifact {artifact['id']} extraction",
                  reserve_bytes=expanded + 512 * 1024**2,
                  reserve_inodes=count + 1024)
    extract(archive, target)
    archive.unlink()


def pinned_artifact(run_id, artifact_id, digest, raw, api=gh):
    """Select the uniquely live archive, even if a later producer job failed."""
    endpoint = f"repos/FlareZ123/bb6/actions/runs/{run_id}/artifacts?per_page=100"
    rows = api(endpoint)["artifacts"]
    after = STAGES[raw][1]
    matches = [a for a in rows if a["name"] == f"canonical{after}-kernel-delta"
               and not a["expired"]]
    require(len(matches) == 1, f"missing/ambiguous Canonical{after} archive")
    art = matches[0]
    require(art["id"] == artifact_id and art["digest"] == "sha256:" + digest
            and art["size_in_bytes"] > 0, f"wrong Canonical{after} archive pin")
    return art


def check_resume_lineage(base_receipt, receipts, remotes):
    """Do not substitute equal-count but different accepted predecessors."""
    r36, r35, r34 = receipts
    require(r36["canonical37_predecessor"] == base_receipt, "wrong Canonical37 base")
    require(r34["canonical37_run_id"] == base_receipt["run_id"], "wrong Raw49 base run")
    require(r34["raw42_predecessor_sha256"] == remotes[0]["source_receipt_sha256"],
            "wrong Raw49 Canonical36 receipt")
    require(r35.get("raw42_remote_resume") in (None, remotes[0]),
            "wrong Raw43 remote Canonical36 predecessor")
    require(r34.get("raw43_remote_resume") in (None, remotes[1]),
            "wrong Raw49 remote Canonical35 predecessor")


def resume_canonical34(args, work, evidence, linked):
    from canonical37_object_closure import verify_canonical37_object
    pins = parse_resume(args.canonical34_resume)
    base_receipt, _, base = verify_canonical37_object(
        args.canonical37_base_run_id, args.canonical37_base_dir, work)
    base_pin = base_receipt["manifest_sha256"]
    deltas, manifests, receipts, remotes = [], [], [], []
    for raw, (run_id, artifact_id, digest) in zip((42, 43, 49), pins):
        after = STAGES[raw][1]
        target = args.raw49_work.resolve().parent / f"canonical{after}-kernel-delta"
        art = pinned_artifact(run_id, artifact_id, digest, raw)
        exact_download(work, art, target)
        pin = sha(target / "delta.json")
        remote = authenticate_remote_delta(target, pin, run_id, raw, gh)
        require(remote["artifact_id"] == artifact_id and
                remote["artifact_digest"] == "sha256:" + digest, "remote pin changed")
        receipt_path = target / "evidence" / STAGES[raw][6]
        require(sha(receipt_path) == remote["source_receipt_sha256"], "source receipt changed")
        deltas.append(target)
        manifests.append(pin)
        receipts.append(json.loads(receipt_path.read_text()))
        remotes.append(remote)
    require(deltas[-1] == args.raw49_work.resolve(), "wrong Raw49 delta path")
    check_resume_lineage(base_receipt, receipts, remotes)
    chain = materialize(base, base_pin, deltas, manifests, linked)
    require(len(chain) == 3 and chain[-1]["remaining_residual_count"] == 34,
            "wrong authenticated Canonical34 edge")
    for name in ("manifest.json", "closure_receipt.json"):
        shutil.copy2(base / name, linked / name)
    receipt = {"canonical37": base_receipt, "canonical36": remotes[0],
               "canonical35": remotes[1], "canonical34": remotes[2]}
    (evidence / "canonical34-remote-resume.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            out.write(f"base_pin={base_pin}\n")
            for count, pin in zip((36, 35, 34), manifests):
                out.write(f"delta{count}_pin={pin}\n")
    print("PASS: authenticated three exact predecessor deltas; no earlier replay", flush=True)
    return remotes[-1]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raw49-work",type=Path,required=True)
    p.add_argument("--linked-dir",type=Path,required=True)
    p.add_argument("--raw46-run-id",type=int,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--chunk-size",type=int,default=64)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--resume-from",type=Path)
    p.add_argument("--canonical34-resume")
    p.add_argument("--canonical37-base-run-id", type=int)
    p.add_argument("--canonical37-base-dir", type=Path)
    a=p.parse_args()
    remote_args = (a.canonical34_resume, a.canonical37_base_run_id, a.canonical37_base_dir)
    if any(remote_args) and not all(remote_args):
        p.error("remote Canonical34 requires all three archive pins and the explicit native base")
    work=a.work.resolve()
    work.mkdir(parents=True,exist_ok=False)
    evidence=work/"evidence"
    evidence.mkdir()
    linked=a.linked_dir.resolve()
    remote = resume_canonical34(a, work, evidence, linked) if all(remote_args) else None
    pred_file=a.raw49_work.resolve()/"evidence/canonical34-raw49-after-raw43.json"
    pred=json.loads(pred_file.read_text())
    rev=subprocess.check_output(["git","rev-parse","HEAD"],cwd=REPO,text=True).strip()
    if remote:
        require(pred["source_revision"]==remote["head_sha"] and
                sha(pred_file)==remote["source_receipt_sha256"],
                "remote predecessor revision/receipt mismatch")
    else:
        require(pred["source_revision"]==rev,"predecessor must be from current authenticated invocation")
    require(pred["previous_residual_count"]==35 and pred["remaining_residual_count"]==34,
            "wrong exact predecessor roster")
    require(pred["exact_at_champion_score"]==PRED+".exact_at_champion_score","wrong predecessor theorem")
    require(PRED+".sound_integrated" in pred["axioms"] and
            all(set(ax)<=STANDARD for ax in pred["axioms"].values()),"predecessor axiom gate failed")
    pred_obj=linked/"Raw49Canonical34AfterRaw43KernelBridge.olean"
    require(sha(pred_obj)==pred["root_olean_sha256"],"predecessor root object mismatch")

    run,arts=list_artifacts(a.raw46_run_id)
    require(run["conclusion"]=="success" and run["path"].split("@")[0]==
            ".github/workflows/agent46-raw13-cut.yml","wrong Raw46 producer")
    require("raw46PackedRootComplete" in run["display_title"],"not an unconditional root producer")
    matches=[x for x in arts if x["name"]=="raw46-packed-complete-root"]
    require(len(matches)==1,"missing unique full Raw46 closure")
    art=matches[0]
    parent=work/"parent"
    require(a.raw46_run_id == 47368274713 and art["id"] == 15859157581,
            "wrong pinned complete Raw46 parent")
    exact_download(work, art, parent)
    mf=parent/"manifest.json"
    m=json.loads(mf.read_text())
    require(m["artifact_name"]==art["name"] and m["claim"]=={
        "theorem":PARENT_THEOREM,"parent_table":PARENT_TABLE,"weighted_bound":120000},
        "wrong parent claim")
    pin=re.search(r" source=([0-9a-f]{40})$",run["display_title"])
    require(pin and m["proof_source_revision"]==pin.group(1),"proof checkout mismatch")
    require(m["workflow"]["workflow_head_sha"]==run["head_sha"],"workflow revision mismatch")
    graph=prior_graph(parent,{ROOT},PARENT_THEOREM,120000,a.raw46_run_id)
    require(set(graph)=={x["module"] for x in m["modules"]} and
            len(graph)==m["module_count"],"not an exact root-reachable proof closure")
    require(sha(graph[ROOT][0])==sha(HERE/(ROOT+".lean")),"tracked root source mismatch")
    require(len(m["roots"])==1 and m["roots"][0]["module"]==ROOT and
            m["roots"][0]["source_sha256"]==sha(graph[ROOT][0]),"root receipt mismatch")

    raw42=load("a12_raw42_consumer",A10/"consume.py")
    raw43=load("a12_raw43_consumer",A25/"consume_after_raw42.py")
    source_check=raw42.a29.raw39.source_check
    profiles={}
    roots={}
    def check(source,ns,targets):
        names=[ns+"."+n for n in targets]
        obj,ax=source_check(source,linked,evidence,names)
        require(set(ax)==set(names) and all(set(x)<=STANDARD for x in ax.values()),
                f"source axiom gate failed for {source}")
        profiles.update(ax)
        roots[obj.name]=sha(obj)
        return obj

    check(HERE/"Raw46Canonical37Conditional.lean","BB6.Agent12Raw46Canonical37Conditional",
          ["p46_count37","p46_id37","p46_root","count36","raw46_removed",
           "conditional_sound","conditional_exact_at_champion"])
    check(HERE/"Raw46AfterCanonical34Conditional.lean",COND,
          ["parent_count34","parent_id34","parent_root","count33","removed_parent_absent",
           "conditional_sound","conditional_exact_at_champion"])
    tool=raw42.a29.raw39.compile_stage_kernel(work,linked)
    report,objects,_=raw43.relocate_dag_chunked(
        producer_files=[v[1] for v in graph.values()],base=linked,
        work=work/"raw46-kernel-replay",root_module=ROOT,
        root_names=[PARENT_THEOREM,PARENT_LITERAL],prefix="A12Raw46Slice",
        tool=tool,comparator_batch=A11/"CompareKernelImportsBatch.lean",
        allow_compatible=True,chunk_size=a.chunk_size,jobs=a.jobs,resume_from=a.resume_from,
        object_installer=hardlink_object,space_gate=require_space)
    require(report["complete"],"incomplete kernel transport")
    require_space(linked, "Raw46 before immutable merge")
    merged = merge_objects(objects, linked)
    print(f"Raw46 immutable merge: {merged} object paths", flush=True)
    allocated_inventory(linked, work, parent)
    require_space(linked, "Raw46 before bridge and final source checks")
    root=report["staged_root"]
    table=report["root_names"][PARENT_LITERAL]
    theorem=report["root_names"][PARENT_THEOREM]
    require(all(re.fullmatch(r"[A-Za-z0-9_.]+",x) for x in (root,table,theorem)),
            "invalid relocated root names")
    bridge=work/"Raw46KernelBridge.lean"
    bridge.write_text(f"""import {root}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent12Raw46KernelBridge
open BB6Coverage BB6.Agent13BlankDelay
abbrev parent : PartialMachine := {table}
theorem cover : Cover (WeightedBound 6766859) parent := by
  have h : Cover (WeightedBound 120000) parent := {theorem}
  refine Cover.leaf parent ?_
  intro m hm k d hk hd
  exact Nat.le_trans (h.sound m hm k d hk hd) (by decide)
#print axioms cover
end BB6.Agent12Raw46KernelBridge
""")
    check(bridge,"BB6.Agent12Raw46KernelBridge",["cover"])
    final=check(HERE/"Raw46Canonical33AfterRaw49.lean",FINAL,
                ["literal_eq_parent","p46_cover","count33","sound_integrated","sound_at",
                 "exact_at_champion_score"])
    receipt={
        "status":"source-accepted Raw46 successor of authenticated Canonical34",
        "source_revision":rev,"previous_residual_count":34,"remaining_residual_count":33,
        "raw49_predecessor_sha256":sha(pred_file),
        "raw49_remote_resume":remote,
        "raw46_parent":{"run_id":a.raw46_run_id,"artifact_id":art["id"],
          "artifact_digest":art["digest"],"manifest_sha256":sha(mf),
          "theorem":PARENT_THEOREM,"parent_table":PARENT_TABLE,"weighted_bound":120000},
        "raw46_transport":report,"source_roots":roots,"root_olean_sha256":sha(final),
        "exact_at_champion_score":FINAL+".exact_at_champion_score","axioms":profiles,
    }
    (evidence/"canonical33-raw46-after-raw49.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print("PASS: authenticated Raw46 parent transported into Canonical34; 33 Covers remain",flush=True)

if __name__=="__main__":
    main()
