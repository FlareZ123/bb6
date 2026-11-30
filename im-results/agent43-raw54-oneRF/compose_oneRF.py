#!/usr/bin/env python3
"""Compose source-accepted F0 children into the exact E1=1RF parent cut."""
import argparse
import hashlib
import json
import os
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "tools"))
import lean_compile_closure as lc

MOVES = [f"{w}{d}{q}" for w in range(2) for d in "LR" for q in "ABCDEF"]
PARENT = "1RB---1RC---0RD---1LD0LE---1RF------"
NS = "BB6.Agent43.Raw54RootOneRF.ChoiceBranches."

def module(move):
    return f"Raw54OneRFChoiceBranch{int(move):02d}Closed"

def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

def merge(inputs, runs, out):
    out.mkdir(parents=True, exist_ok=False)
    variants, receipts, revisions, base = {}, {}, set(), None
    for move, run in sorted(runs.items(), key=lambda item: int(item[1]), reverse=True):
        paths = list((inputs / move).rglob("manifest.json"))
        assert len(paths) == 1, (move, paths)
        path = paths[0]
        m = json.loads(path.read_text())
        assert m["schema_version"] == 1
        assert str(m["workflow"]["run_id"]) == str(run)
        assert m["claim"]["theorem"] == NS + module(move) + ".cover"
        assert m["claim"]["weighted_bound"] == 100000
        assert m["claim"]["parent_table"] == PARENT[:30]+MOVES[int(move)]+PARENT[33:]
        if base is None:
            base = m
        else:
            assert m["lean_version"] == base["lean_version"]
            assert m["lean_binary"]["sha256"] == base["lean_binary"]["sha256"]
        revisions.update(m["source_revisions"])
        revisions.add(m["proof_source_revision"])
        own = {e["module"]: e for e in m["modules"]}
        assert len(own) == len(m["modules"])
        for name, e in own.items():
            deps = [{"module": d, "identity": own[d]["module_identity_sha256"]}
                    for d in sorted(e["project_imports"])]
            assert digest(deps) == e["import_closure_sha256"], name
            identity = {k: e[k] for k in ("module", "source_sha256", "project_imports", "olean_sha256", "import_closure_sha256")}
            assert digest(identity) == e["module_identity_sha256"], name
            rel = Path(name.replace(".", "/") + ".lean")
            obj = Path(e["olean_path"])
            assert not obj.is_absolute() and ".." not in obj.parts
            src, olean = path.parent / rel, path.parent / obj
            assert lc.sha256_file(src) == e["source_sha256"], name
            assert lc.sha256_file(olean) == e["olean_sha256"], name
            assert lc.parse_imports(src) == e["project_imports"], name
            variants.setdefault(name, []).append((move, e, src, olean))
        receipts[move] = own
        print(move, "authenticated modules:", len(own), flush=True)

    # Choose a coherent anchor, rather than the newest variant independently
    # at each collision. A cache hit requires the full selected import closure.
    # The common compiler verifies every reused identity and rebuilds misses.
    roots = [module(m) for m in sorted(runs)]
    def choose(anchor):
        selected = {n: next(v for v in variants[n] if v[0] == anchor)
                    for n in receipts[anchor]}
        reusable, visiting = set(selected), set()
        def resolve(n):
            if n in selected:
                return
            assert n not in visiting, n
            visiting.add(n)
            opts = variants[n]
            for v in opts:
                e = v[1]
                for d in e["project_imports"]:
                    resolve(d)
                deps = [{"module": d, "identity": selected[d][1]["module_identity_sha256"]}
                        for d in sorted(e["project_imports"])]
                if all(d in reusable for d in e["project_imports"]) and digest(deps) == e["import_closure_sha256"]:
                    selected[n] = v
                    reusable.add(n)
                    break
            else:
                selected[n] = opts[0]
            visiting.remove(n)
        for n in roots:
            resolve(n)
        relevant = set()
        def visit(n):
            if n in relevant:
                return
            relevant.add(n)
            for d in selected[n][1]["project_imports"]:
                visit(d)
        for n in roots:
            visit(n)
        return {n: selected[n] for n in relevant}, reusable & relevant

    best = None
    for anchor in receipts:
        chosen, reusable = choose(anchor)
        score = (len(reusable), -len(chosen))
        print("Anchor", anchor, "reuse", len(reusable), "rebuild", len(chosen)-len(reusable), flush=True)
        if best is None or score > best[0]:
            best = score, anchor, chosen, reusable
    _, anchor, chosen, reusable = best
    print("Selected anchor", anchor, "reuse", len(reusable), "rebuild", len(chosen)-len(reusable), flush=True)
    entries = []
    for name, (_, e, src, olean) in sorted(chosen.items()):
        target = out / (name.replace(".", "/") + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        os.link(src, target)
        if name in reusable:
            target = out / e["olean_path"]
            target.parent.mkdir(parents=True, exist_ok=True)
            os.link(olean, target)
            entries.append(e)
    m = dict(base, modules=entries, module_count=len(entries),
             source_revisions=sorted(revisions), label="Raw54 one-RF child union",
             roots=[], claim={"theorem": None, "parent_table": None, "weighted_bound": None})
    (out / "manifest.json").write_text(json.dumps(m, indent=2, sort_keys=True) + "\n")


def generate(runs, out):
    # Missing branch receipts remain explicit hypotheses. They are never
    # silently treated as proofs or excluded from the complete 24-move split.
    rows = []
    missing = []
    for idx, move in enumerate(MOVES):
        k = str(idx)
        if k in runs:
            src = NS + module(k)
            p = src.removesuffix("Closed") + ".p"
            rows.append(f".bounded {p} 100000 (fun m hm => {src}.cover.sound m hm)")
        else:
            rows.append(".unresolved")
            missing.append(move)
    missing.sort(key=lambda m: (m[2], m[0], m[1]))
    addresses = ",".join("⟨" + str(m[0] == "1").lower() + "," +
        str(m[1] == "R").lower() + "," + str(ord(m[2])-65) + "⟩" for m in missing)
    imports = ["import ZeroLAConditional", "import ZeroLAPrefix"] + [
        "import " + module(k) for k in sorted(runs, key=int)]
    namespace = "BB6.Agent43.Raw54RootOneRF.Joined"
    body = f"""set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {namespace}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
def table : PartialMachine := FAR.fromCodes [7,24,11,24,13,24,14,16,24,23,24,24]
def tree : Cut := .split 7 (5,false) (byCutMove [
{",".join(rows)}])
theorem checked : check 100000 table 6 tree = true :=
  (BB6.Agent43.Raw54ZeroLA.prefixCheck_eq _ _ _ _).symm.trans (by decide)
theorem residual_count : (residuals table 6 tree).length = {len(missing)} := by decide
theorem open_mass : openMass 6 6 tree = {len(missing)*25**5} := by decide
def remainingMoves : List Move := [{addresses}]
theorem residual_addresses : (residuals table 6 tree).map Prod.fst = remainingMoves.map (fun mv => [mv]) := by decide
theorem conditional_bound
    (h : ∀ e ∈ residuals table 6 tree, ∀ m, compatible e.2 m → WeightedBound 100000 m)
    (m : Machine) (hm : compatible table m) : WeightedBound 100000 m :=
  BB6.Agent43.Raw54ZeroLA.conditional 100000 table tree (by decide) checked
    (BB6.Agent43.Raw54ZeroLA.codes_nohalt _) h m hm
#print axioms conditional_bound
#print axioms residual_addresses
"""
    if not missing:
        body += """theorem closed : closedCut 6 tree = true := by decide
theorem bound (m : Machine) (hm : compatible table m) : WeightedBound 100000 m :=
  BB6.Agent43.Raw54ZeroLA.complete 100000 table tree (by decide)
    (BB6.Agent43.Raw54ZeroLA.codes_nohalt _) checked closed m hm
theorem cover : Cover (WeightedBound 100000) table := Cover.leaf table bound
#print axioms bound
#print axioms cover
"""
    root = out / "Raw54OneRFJoined.lean"
    root.write_text("\n".join(imports) + "\n" + body + "end " + namespace + "\n")
    print("Remaining:", missing, flush=True)
    return root

def main():
    p = argparse.ArgumentParser()
    p.add_argument("inputs", type=Path)
    p.add_argument("merged", type=Path)
    p.add_argument("work", type=Path)
    p.add_argument("runs")
    a = p.parse_args()
    inputs, merged, work = (x.resolve() for x in (a.inputs, a.merged, a.work))
    runs = json.loads(a.runs)
    assert runs and set(runs) <= {str(i) for i in range(24)}
    merge(inputs, runs, merged)
    root = generate(runs, merged)
    for src in merged.rglob("*.lean"):
        lc.OVERRIDES[".".join(src.relative_to(merged).with_suffix("").parts)] = str(src)
    lc.compile_closure(roots=[root], workdir=work, jobs=2, lean="lean",
        extra_source_roots=[merged], manifest_path=work/"manifest.json",
        label="Raw54 one-RF exact joined residual reduction",
        theorem="BB6.Agent43.Raw54RootOneRF.Joined."+("cover" if len(runs)==24 else "conditional_bound"),
        parent_table=PARENT, weighted_bound=100000, artifact_name="raw54-one-rf-joined",
        provenance_inputs=[HERE/"compose_oneRF.py"],
        precompiled_manifest_path=merged/"manifest.json", precompiled_dir=merged)

if __name__ == "__main__":
    main()
