#!/usr/bin/env python3
"""Optional Raw46 consumer after the actual accepted Canonical34 chain.

Do not dispatch a second Canonical37 replay. Run in the successful Raw42 ->
Raw43 -> Raw49 consumer environment, after preserving its independent receipt.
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
from assemble_packed_parent import (
    download, extract, gh, list_artifacts, prior_graph, require, sha, STANDARD,
)

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
A10=HERE.parent/"agent10-raw42-after-raw47"
A11=HERE.parent/"agent11-raw39"
A25=HERE.parent/"agent25-raw43"
A49=HERE.parent/"agent49-raw49-integration"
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

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--raw49-work",type=Path,required=True)
    p.add_argument("--linked-dir",type=Path,required=True)
    p.add_argument("--raw46-run-id",type=int,required=True)
    p.add_argument("--work",type=Path,required=True)
    p.add_argument("--chunk-size",type=int,default=64)
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--resume-from",type=Path)
    a=p.parse_args()
    work=a.work.resolve()
    work.mkdir(parents=True,exist_ok=False)
    evidence=work/"evidence"
    evidence.mkdir()
    linked=a.linked_dir.resolve()
    pred_file=a.raw49_work.resolve()/"evidence/canonical34-raw49-after-raw43.json"
    pred=json.loads(pred_file.read_text())
    rev=subprocess.check_output(["git","rev-parse","HEAD"],cwd=REPO,text=True).strip()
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
    extract(download(work,art["id"],art["digest"].removeprefix("sha256:")),parent)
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
        allow_compatible=True,chunk_size=a.chunk_size,jobs=a.jobs,resume_from=a.resume_from)
    require(report["complete"],"incomplete kernel transport")
    for obj in sorted(objects.rglob("*.olean")):
        dest=linked/obj.relative_to(objects)
        dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.exists():
            require(sha(dest)==sha(obj),f"conflicting relocated object {dest}")
        else:
            shutil.copy2(obj,dest)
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
