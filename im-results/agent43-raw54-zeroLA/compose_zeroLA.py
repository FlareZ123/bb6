#!/usr/bin/env python3
"""Compose source-accepted E0 children into the exact zero-LA parent cut."""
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
CYCLES = {
    "0LD": ".closed (.cycle 3 14 false 3)",
    "0RD": ".closed (.cycle 3 9 false 3)",
    "0RE": ".closed (.cycle 7 14 true (-1))",
    "1LD": ".closed (.cycle 10 7 false 2)",
    "0RC": ".closed (.proven BB6.Agent43Raw54ZeroLA.p BB6.Agent43Raw54ZeroLA.never)",
}
PARENT = "1RB---_1RC---_0RD---_1LD0LE_---0LA_------"
NS = "BB6.Agent43.Raw54ZeroLA."

def module(move):
    return "Raw54ZeroLA" + ("One" if move[0] == "1" else "Zero") + move[1:] + "CutRoot"

def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

def merge(inputs, runs, out, anchor_override=None):
    out.mkdir(parents=True, exist_ok=False)
    variants, receipts, revisions, base = {}, {}, set(), None
    for move, run in sorted(runs.items(), key=lambda item: int(item[1]), reverse=True):
        paths = list((inputs / move).rglob("manifest.json"))
        assert len(paths) == 1, (move, paths)
        path = paths[0]
        m = json.loads(path.read_text())
        assert m["schema_version"] == 1
        assert str(m["workflow"]["run_id"]) == str(run)
        assert m["claim"]["theorem"] == NS + module(move) + ".bound"
        assert m["claim"]["weighted_bound"] == 100000
        if m["claim"].get("parent_table"):
            assert m["claim"]["parent_table"] == PARENT.replace("---0LA", move + "0LA")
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
    if anchor_override is not None:
        assert anchor_override in receipts
    for anchor in ([anchor_override] if anchor_override is not None else receipts):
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
             source_revisions=sorted(revisions), label="Raw54 zero-LA child union",
             roots=[], claim={"theorem": None, "parent_table": None, "weighted_bound": None})
    (out / "manifest.json").write_text(json.dumps(m, indent=2, sort_keys=True) + "\n")

def generate(runs, out):
    first = (HERE / "Raw54ZeroLAFirstJoin.lean").read_text()
    lines = first.splitlines()
    imports = [s for s in lines if s.startswith("import ") and "CutRoot" not in s]
    imports += ["import " + module(m) for m in sorted(runs)]
    rows = []
    remaining = []
    for m in MOVES:
        if m in CYCLES:
            rows.append(CYCLES[m])
        elif m in runs:
            name = NS + module(m)
            rows.append(f".bounded {name}.table 100000 {name}.bound")
        else:
            rows.append(".unresolved")
            remaining.append(m)
    # residuals are enumerated by state, then write, then direction.
    remaining.sort(key=lambda m: (m[2], m[0], m[1]))
    count = len(remaining)
    addresses = ",".join("⟨" + str(m[0] == "1").lower() + "," + str(m[1] == "R").lower() + "," + str(ord(m[2])-65) + "⟩" for m in remaining)
    body = first[first.index("set_option"):first.index("def tree")]
    body = body.replace(NS + "Root", NS + "Joined")
    tail = first[first.index("theorem checked"):].replace(NS + "Root", NS + "Joined")
    import re
    tail = re.sub(r"(theorem residual_count : .*? = )16", lambda m: m[1]+str(count), tail)
    tail = tail.replace("156250000", str(count*25**5))
    tail = re.sub(r"def remainingMoves : List Move := \[.*?\]", "def remainingMoves : List Move := [" + addresses + "]", tail)
    if not remaining:
        end = "end BB6.Agent43.Raw54ZeroLA.Joined"
        assert end in tail
        tail = tail.replace(end, """theorem closed : closedCut 6 tree = true := by decide
theorem bound (m : Machine) (hm : compatible table m) : WeightedBound 100000 m :=
  BB6.Agent43.Raw54ZeroLA.complete 100000 table tree (by decide)
    (BB6.Agent43.Raw54ZeroLA.codes_nohalt _) checked closed m hm
theorem cover : Cover (WeightedBound 100000) table := Cover.leaf table bound

#print axioms bound
#print axioms cover
""" + end)
    root = out / "Raw54ZeroLAJoined.lean"
    root.write_text("\n".join(imports) + "\n" + body + "def tree : Cut := .split 11 (4,false) (byCutMove [\n" + ",\n".join(rows) + "])\n" + tail)
    print("Remaining:", remaining, flush=True)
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
    assert runs and set(runs) <= set(MOVES) - set(CYCLES)
    merge(inputs, runs, merged)
    root = generate(runs, merged)
    for src in merged.rglob("*.lean"):
        lc.OVERRIDES[".".join(src.relative_to(merged).with_suffix("").parts)] = str(src)
    lc.compile_closure(roots=[root], workdir=work, jobs=2, lean="lean",
        extra_source_roots=[merged], manifest_path=work/"manifest.json",
        label="Raw54 zero-LA exact joined residual reduction",
        theorem=NS+("Joined.cover" if set(runs) == set(MOVES)-set(CYCLES) else "Joined.conditional_bound"), parent_table=PARENT,
        weighted_bound=100000, artifact_name="raw54-zero-la-joined",
        provenance_inputs=[HERE/"compose_zeroLA.py", HERE/"Raw54ZeroLAFirstJoin.lean"],
        precompiled_manifest_path=merged/"manifest.json", precompiled_dir=merged)

if __name__ == "__main__":
    main()
