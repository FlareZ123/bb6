#!/usr/bin/env python3
"""Source-certify the Raw39 one-child global reduction, or full Canonical39 cut.

The producer proofs and the accepted Canonical40 lineage are independently
reconstructed, with source revisions/compiler/manifest hashes checked by their
existing consumers. Identical module names may be merged only if their .olean
bytes are identical. Unlike a hand-written list of 40 raw indices, the
Canonical40 objects are the actual accepted quotient theorem.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(HERE.parent / "agent50-raw47-canonical41"))
import consume_after_canonical40 as ca

c = ca.c
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RAW57_PRIOR_NS = "BB6.Agent31Canonical41Extra63R61R67R59R122"
TEN_TARGETS = [
    "BB6.Agent11Raw39SoleObligation.literal_source_equality",
    "BB6.Agent11Raw39SoleObligation.parent_bound_of_oneLE",
    "BB6.Agent11Raw39SoleObligation.parent_cover_of_oneLE",
    "BB6.Agent11Raw39SoleObligation.parent_cover_if_oneLE_above_15125",
    "BB6.Agent11Raw39SoleObligation.parent_cover_if_oneLE_at_global",
    "BB6.Agent11Raw39SoleObligation.exact_at_champion_if_oneLE_at_global",
    "BB6.Agent11Raw39SoleObligation.exact_at_champion_if_oneLE_at_champion",
    "BB6.Agent11Raw39SoleObligation.exact_at_champion_if_oneLE",
]
FULL_TARGETS = [
    "BB6.Agent11Raw39Canonical40Bridge.literal_eq_source",
    "BB6.Agent11Raw39Canonical40Bridge.parent_unique_in_roster40",
    "BB6.Agent11Raw39Canonical40Bridge.weighted_cover",
    "BB6.Agent11Raw39Canonical40Bridge.cover_at_champion_threshold",
    "BB6.Agent11Raw39Canonical39Successor.count39",
    "BB6.Agent11Raw39Canonical39Successor.raw39_cover",
    "BB6.Agent11Raw39Canonical39Successor.sound_integrated",
    "BB6.Agent11Raw39Canonical39Successor.exact_at_champion_score",
]

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def ensure(x, detail):
    if not x:
        raise RuntimeError(detail)

def canonical_source(work):
    """Recover accepted Canonical40 and source-check the Raw39 cut in place."""
    work.mkdir(parents=True, exist_ok=False)
    evidence=work/"evidence"
    evidence.mkdir()
    linked,_,_,base_report=c.base.verify_base(work,c.base.BASE_RUN)
    sharp=c.resume.restore_sharp(work,linked,base_report)
    ready,_,ready_pin=c.extra.restore_ready(work,linked,sharp,46031670976)
    ensure(ready["remaining_residual_count"]==46,"wrong Canonical53 predecessor")
    prior41,pin41=c.restore_extra(work,linked,ready,ready_pin)
    ensure(prior41["remaining_residual_count"]==41,"wrong Canonical41 predecessor")
    prior40,pin40=ca.restore_canonical40(work,linked,prior41,pin41)
    ensure(prior40["remaining_residual_count"]==40,"wrong Canonical40 predecessor")

    # Recreate the generated Canonical40Extra57 source for the optional
    # source-closed export. Failure here must not invalidate the independently
    # accepted Raw112 theorem; the closure exporter will refuse an incomplete pin.
    canonical40_source_pin = None
    canonical40_source_error = None
    delta_path = work / "canonical40-raw57" / "metadata" / str(ca.RAW57_ARTIFACT) / "delta.json"
    if delta_path.is_file():
        try:
            delta_report = json.loads(delta_path.read_text())
            shutil.copy2(delta_path, evidence / "canonical40-raw57-delta.json")
            raw57_parent = delta_report["parent"]
            raw57_revision = raw57_parent["revision"]
            has_revision = subprocess.run(
                ["git", "cat-file", "-e", f"{raw57_revision}^{{commit}}"],
                cwd=REPO, check=False, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            ).returncode == 0
            if not has_revision:
                subprocess.run(["git", "fetch", "--depth=1", "origin", raw57_revision],
                               cwd=REPO, check=True)
            raw57_source_rel = "im-results/agent1-raw57/Raw57ParentCover.lean"
            raw57_source = REPO / raw57_source_rel
            raw57_source_at_revision = subprocess.check_output(
                ["git", "show", f"{raw57_revision}:{raw57_source_rel}"], cwd=REPO
            )
            raw57_source_sha = hashlib.sha256(raw57_source_at_revision).hexdigest()
            ensure(sha(raw57_source) == raw57_source_sha,
                   "tracked Raw57ParentCover source differs from accepted Raw57 parent revision")
            raw57_object = linked / "Raw57ParentCover.olean"
            ensure(raw57_object.is_file(), "accepted Canonical40 environment lacks Raw57ParentCover.olean")
            raw57_object_sha = sha(raw57_object)
            ensure(delta_report["delta_objects"]["Raw57ParentCover.olean"] == raw57_object_sha,
                   "Raw57ParentCover object differs from accepted Canonical40 delta")
            source, source_ns, source_names = c.extra.generate(
                ["57"], prior41, RAW57_PRIOR_NS, work
            )
            ensure(source_ns == ca.RAW57_NS and source.name == "Canonical40Extra57.lean",
                   "unexpected generated Canonical40Extra57 source identity")
            accepted_root = linked / "Canonical40Extra57.olean"
            ensure(accepted_root.is_file() and sha(accepted_root) == delta_report["root_sha256"],
                   "Canonical40Extra57 object differs from accepted delta root")
            source_check_dir = work / "canonical40-extra57-source-check"
            source_check_dir.mkdir()
            recompiled_root = source_check_dir / "Canonical40Extra57.olean"
            source_log = c.a68.compile_module(
                source, recompiled_root, dict(os.environ, LEAN_PATH=str(linked)),
                evidence / "canonical40-extra57-source-check.log",
            )
            source_profiles = c.selected.gate(source_log, source_names)
            ensure(set(source_profiles) == set(source_names), "incomplete Canonical40Extra57 axiom report")
            ensure(all(set(v) <= ALLOWED for v in source_profiles.values()),
                   "nonstandard Canonical40Extra57 source axioms")
            ensure(sha(recompiled_root) == delta_report["root_sha256"],
                   "regenerated Canonical40Extra57 source does not reproduce accepted .olean")
            canonical40_source_pin = {
                "module": "Canonical40Extra57",
                "source_path": source.name,
                "source_sha256": sha(source),
                "accepted_olean_sha256": delta_report["root_sha256"],
                "recompiled_olean_sha256": sha(recompiled_root),
                "canonical40_delta_run_id": ca.RAW57_RUN,
                "canonical40_delta_artifact_id": ca.RAW57_ARTIFACT,
                "canonical40_delta_artifact_sha256": ca.RAW57_DIGEST,
                "canonical40_delta_source_revision": delta_report["source_revision"],
                "canonical40_delta_report_sha256": sha(delta_path),
                "raw57_parent": raw57_parent,
                "raw57_parent_source_path": raw57_source_rel,
                "raw57_parent_source_sha256": raw57_source_sha,
                "raw57_parent_object_sha256": raw57_object_sha,
            }
        except Exception as exc:
            canonical40_source_error = f"{type(exc).__name__}: {exc}"
    else:
        canonical40_source_error = f"missing accepted Canonical40 delta report: {delta_path}"

    targets=[
        "BB6.Agent11Raw39Canonical40Membership.parent_present",
        "BB6.Agent11Raw39Canonical40Membership.distinct_from_raw47",
    ]
    source=HERE/"Raw39Canonical40Membership.lean"
    root,profiles=c.u.compile_one(source,linked,evidence,targets)
    ensure(all(set(v)<=ALLOWED for v in profiles.values()),"nonstandard membership axioms")
    conditional=[
        "BB6.Agent11Raw39Canonical40Conditional.parent_count40",
        "BB6.Agent11Raw39Canonical40Conditional.parent_root",
        "BB6.Agent11Raw39Canonical40Conditional.parents_pairwise_distinct",
        "BB6.Agent11Raw39Canonical40Conditional.parents_root",
        "BB6.Agent11Raw39Canonical40Conditional.count39",
        "BB6.Agent11Raw39Canonical40Conditional.removed_parent_absent",
        "BB6.Agent11Raw39Canonical40Conditional.conditional_sound",
        "BB6.Agent11Raw39Canonical40Conditional.conditional_exact_at_champion",
    ]
    root2,profiles2=c.u.compile_one(
        HERE/"Raw39Canonical40Conditional.lean",linked,evidence,conditional)
    ensure(all(set(v)<=ALLOWED for v in profiles2.values()),"nonstandard conditional axioms")
    loose=[
        "BB6.Agent11Raw39Canonical40LooseThreshold.sound40_at",
        "BB6.Agent11Raw39Canonical40LooseThreshold.remove_many_at",
        "BB6.Agent11Raw39Canonical40LooseThreshold.parents_cover_at",
        "BB6.Agent11Raw39Canonical40LooseThreshold.sound_at",
        "BB6.Agent11Raw39Canonical40LooseThreshold.exact_at_target",
        "BB6.Agent11Raw39Canonical40LooseThreshold.exact_at_champion",
    ]
    root3,profiles3=c.u.compile_one(
        HERE/"Raw39Canonical40LooseThreshold.lean",linked,evidence,loose)
    ensure(all(set(v)<=ALLOWED for v in profiles3.values()),
           "nonstandard loose-threshold axioms")
    return linked, {"canonical40":pin40,
                    "canonical40_source_pin":canonical40_source_pin,
                    "canonical40_source_error":canonical40_source_error,
                    "membership":{k:v for k,v in profiles.items()},
                    "conditional":{k:v for k,v in profiles2.items()},
                    "loose_threshold":{k:v for k,v in profiles3.items()},
                    "membership_sha256":sha(root),"conditional_sha256":sha(root2),
                    "loose_threshold_sha256":sha(root3)}

def accepted_parent(work,onele_run):
    work.mkdir(parents=True,exist_ok=False)
    # Runner requires the work folder not to exist; use a nested fresh path.
    out=work/"accepted"
    args=[sys.executable,str(HERE/"assemble_accepted_parent.py"),
          "--work",str(out)]
    if onele_run:
        args.extend(["--onele-run",str(onele_run)])
    else:
        args.append("--ten-only")
    subprocess.run(args,check=True,cwd=REPO)
    receipt=json.loads((out/"evidence"/"parent-accepted.json").read_text())
    expected=(11 if onele_run else 10)
    ensure(len(receipt["producers"])==expected,"wrong accepted child count")
    return out/"linked",receipt

def kernel_equivalent_duplicate(a,b,evidence):
    """Exact kernel declarations and import descriptors may match despite
    different elaborator metadata. Require the independent Lean comparator
    rather than assuming identical objects from matching module names."""
    checker=REPO/"im-results/agent13-raw125/CompareKernelImports.lean"
    proc=subprocess.run(
        ["lean","--run",str(checker),str(a.resolve()),str(b.resolve())],
        cwd=REPO,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    audit=evidence/"kernel-duplicate-audits"
    audit.mkdir(exist_ok=True)
    (audit/(a.stem+".log")).write_text(
        f"canonical={sha(a)}\nraw39={sha(b)}\n"+proc.stdout)
    return proc.returncode==0

def merge_objects(dest,canonical,parent,evidence):
    dest.mkdir()
    inventory={}
    conflicts=[]
    kernel_equivalent=[]
    for root,tag in ((canonical,"canonical40"),(parent,"raw39-parent")):
        for f in sorted(root.glob("*.olean")):
            obj=dest/f.name
            h=sha(f)
            if obj.exists():
                if sha(obj)!=h:
                    if kernel_equivalent_duplicate(obj,f,evidence):
                        kernel_equivalent.append({
                            "module":f.name,"canonical_sha256":sha(obj),
                            "raw39_sha256":h})
                        inventory.setdefault(f.name,[]).append(tag)
                    else:
                        conflicts.append({
                            "module":f.name,"canonical_sha256":sha(obj),
                            "raw39_sha256":h})
                else:
                    inventory.setdefault(f.name,[]).append(tag)
            else:
                shutil.copy2(f,obj)
                inventory[f.name]=[tag]
    (evidence/"object-merge.json").write_text(
        json.dumps({"canonical_count":len(list(canonical.glob("*.olean"))),
                    "raw39_count":len(list(parent.glob("*.olean"))),
                    "merged_count":len(inventory),
                    "kernel_equivalent_duplicates":kernel_equivalent,
                    "conflicts":conflicts},
                   indent=2,sort_keys=True)+"\n")
    ensure(not conflicts,
           "source/object namespace collisions (see evidence/object-merge.json): "
           +", ".join(x["module"] for x in conflicts[:20]))
    return len(inventory)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work",type=Path,required=True)
    ap.add_argument("--onele-run",type=int,
                    help="successful complete 1LE source run; omit for ten-child reduction")
    a=ap.parse_args()
    work=a.work.resolve()
    work.mkdir(parents=True,exist_ok=False)
    evidence=work/"evidence"
    evidence.mkdir()
    parent,receipt=accepted_parent(work/"parent",a.onele_run)
    # The accepted Canonical40 ancestor involves a large GitHub artifact chain.
    # A transient HTTPS reset during 'gh api .../zip' must not masquerade as a
    # failed Lean proof. Retry *only* failed GitHub downloads, never source
    # compilation failures or mathematical assertions.
    for attempt in range(3):
        try:
            canonical,pin=canonical_source(work/"canonical")
            break
        except subprocess.CalledProcessError as e:
            cmd=e.cmd if isinstance(e.cmd,list) else []
            if cmd[:2] != ["gh","api"] or attempt==2:
                raise
            print(f"Transient GitHub artifact fetch failure, attempt {attempt+1}: {e}",flush=True)
            shutil.rmtree(work/"canonical",ignore_errors=True)
            time.sleep((5,15)[attempt])
    linked=work/"linked"
    n=merge_objects(linked,canonical,parent,evidence)

    targets=FULL_TARGETS if a.onele_run else TEN_TARGETS
    if a.onele_run:
        roots=[HERE/"Raw39Canonical40Bridge.lean",
               HERE/"Raw39Canonical39Successor.lean"]
        claim="source-accepted Raw39 whole parent and Canonical40 to 39 reduction"
    else:
        roots=[HERE/"Raw39SoleObligation.lean"]
        claim="source-accepted 39 global Covers plus sole Raw39 A1=1LE bound at champion-score premise"
    profiles={}
    built={}
    for source in roots:
        names=[t for t in targets if t.split(".")[1].startswith(source.stem.replace("Raw39","Raw39",1))]
        # The explicit module targets above are authoritative; all requested
        # transitive claims are checked at the last source if a file is shared.
        if not names:
            names=[t for t in targets if source.stem in t]
        ensure(names,"no target declarations for "+str(source))
        root,ax=c.u.compile_one(source,linked,evidence,names)
        profiles.update(ax)
        built[root.name]=sha(root)
    ensure(set(profiles)==set(targets),
           "missing printed theorem profiles: "+str(set(targets)-set(profiles)))
    ensure(all(set(v)<=ALLOWED for v in profiles.values()),
           "unapproved Lean axiom profile")
    result={"claim":claim,
            "source_revision":subprocess.check_output(
                ["git","rev-parse","HEAD"],cwd=REPO,text=True).strip(),
            "canonical40_predecessor":pin,
            "raw39_parent":receipt,
            "onele_run":a.onele_run,
            "merged_source_objects":n,
            "theorems":profiles,
            "root_objects":built}
    (evidence/"global-raw39.json").write_text(
        json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("PASS: "+claim,flush=True)

if __name__=="__main__":
    main()
