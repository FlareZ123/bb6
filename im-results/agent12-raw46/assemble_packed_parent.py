#!/usr/bin/env python3
"""Consume checked Raw46 branch joins at the actual parent proof boundary.

The packed jobs use three fixed dependency archives and per-branch artifacts,
not a single compiled closure. Reconstruct the exact import graph used by
each accepted join, then demand byte-identical shared source/object identities
before importing those objects alongside the accepted older child Covers.
A conflict is an actionable failure, never an invitation to shadow a module.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "tools"))
import lean_compile_closure as closure
from join_packed_raw46 import CYCLES

API = "repos/FlareZ123/bb6/actions"
OLD_RUN = 46305893637
OLD = (15329281117, "3dab968b5d9f69976e2252bda4a9f58cd1374075226332aef6d50e9c07282f3e")
BASE = (
    (15220979453, "834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2", "bulkdeps"),
    (15298585428, "10c723efc5db5cfba581811e58fe41880f4d545f5a248f9d0b968fef39dabd5d", "packed"),
    (15320786139, "bc46571a0b25dfdff36b05e8c26e7d9b7f8f44918dc5f1d2e3b78fdcbf659bf6", "accepted"),
)
OLD_ROOTS = {"Raw46Root", "Raw46OneLBData", "Raw46C1RBData", "Raw46_0Ra", "Raw46_1Rb"}
SIX_RUN = 47333515537
SIX = (15841751560, "85b93c13584bd978198d23b189894119c5f06564718e7e1cc6eeabe386d26875")
SIX_ROOTS = {"Raw46PackedRootSix"}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    return closure.sha256_file(path)

def gh(path):
    return json.loads(subprocess.check_output(["gh", "api", path]))

def download(work, ident, digest):
    require(re.fullmatch(r"[0-9a-f]{64}", digest), f"missing artifact digest: {ident}")
    archive = work / f"{ident}.zip"
    if not archive.exists():
        with archive.open("wb") as stream:
            subprocess.run(["gh", "api", f"{API}/artifacts/{ident}/zip"],
                           stdout=stream, check=True)
    require(sha(archive) == digest, f"artifact digest mismatch: {ident}")
    return archive

def extract(archive, target):
    target.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(archive) as z:
        names = set()
        for i in z.infolist():
            p = PurePosixPath(i.filename)
            require(not p.is_absolute() and ".." not in p.parts and "\\" not in i.filename,
                    f"unsafe archive path: {i.filename}")
            require(not stat.S_ISLNK(i.external_attr >> 16), f"archive symlink: {i.filename}")
            require(i.filename not in names, f"duplicate archive member: {i.filename}")
            names.add(i.filename)
        z.extractall(target)

def fetch_extract(work, ident, digest, dest):
    """Keep the authenticated source/object tree, not duplicate ZIP storage."""
    archive = download(work, ident, digest)
    extract(archive, dest)
    archive.unlink()

def one(root, name):
    hits = list(root.rglob(name))
    require(len(hits) == 1, f"expected one {name} under {root}; got {hits[:5]}")
    return hits[0]

def list_artifacts(run):
    meta = gh(f"{API}/runs/{run}")
    require(meta["status"] == "completed", f"producer {run} is not completed")
    rows = []
    for page in range(1, 100):
        batch = gh(f"{API}/runs/{run}/artifacts?per_page=100&page={page}")["artifacts"]
        rows.extend(a for a in batch if not a["expired"])
        if len(batch) < 100:
            return meta, rows
    raise RuntimeError(f"artifact pagination exceeded: {run}")

def exact_axioms(log, name):
    matches = re.findall(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log, re.M)
    require(len(matches) == 1, f"missing unique axiom report for {name}")
    axioms = {x.strip() for x in matches[0].split(",") if x.strip()}
    require(axioms <= STANDARD, f"nonstandard axioms for {name}: {axioms}")

def verify_sums(directory):
    seen = set()
    for line in (directory / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(PurePosixPath(name).name == name and name not in seen,
                f"unsafe/duplicate branch manifest entry: {name}")
        seen.add(name)
        require(sha(directory / name) == digest, f"branch member digest mismatch: {name}")
    needed = {p.name for p in directory.iterdir() if p.suffix in {".lean", ".olean"}}
    needed.update({"plan.json", "source-ref.txt"})
    require(needed <= seen, f"unhashed branch proof files: {sorted(needed-seen)[:5]}")

def branch_roster(mv):
    cut = 4 if mv in ("1RA", "1LA") else 5
    return sorted({k for k in range(24) if k % 6 <= cut} - CYCLES[mv].keys())

def module_rel(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)

def packed_graph(root, search):
    """Use the original producer's LEAN_PATH ordering, not a repo basename scan."""
    graph = {}
    active = set()
    def visit(module):
        if closure.is_standard(module) or module in graph:
            return
        require(module not in active, f"cyclic import {module}")
        active.add(module)
        relative = module_rel(module, ".olean")
        obj = next((p / relative for p in search if (p / relative).is_file()), None)
        require(obj is not None, f"packed graph missing object {module}")
        src = obj.with_suffix(".lean")
        require(src.is_file(), f"packed graph missing paired source {module}: {obj}")
        deps = closure.parse_imports(src)
        for d in deps:
            visit(d)
        graph[module] = (src, obj, deps)
        active.remove(module)
    visit(root)
    return graph

def prior_graph(directory, roots, expected_theorem, bound, run_id):
    manifest = json.loads((directory / "manifest.json").read_text())
    require(manifest["claim"]["theorem"] == expected_theorem,
            "wrong older Raw46 root receipt")
    require(manifest["claim"]["weighted_bound"] == bound, "wrong older root bound")
    require(manifest["workflow"]["run_id"] == str(run_id), "wrong older root run")
    require(manifest["lean_version"] == subprocess.check_output(["lean", "--version"], text=True).strip(),
            "old/active compiler version mismatch")
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    require(manifest["lean_binary"]["sha256"] == sha(Path(prefix)/"bin/lean"),
            "old/active compiler binary mismatch")
    entries = {e["module"]: e for e in manifest["modules"]}
    compiled = directory / "compiled"
    graph = {}
    def visit(module):
        if closure.is_standard(module) or module in graph:
            return
        require(module in entries, f"old receipt missing module {module}")
        e = entries[module]
        obj = compiled / module_rel(module, ".olean")
        src = compiled / module_rel(module, ".lean")
        require(sha(obj) == e["olean_sha256"] and sha(src) == e["source_sha256"],
                f"older receipt object/source mismatch: {module}")
        deps = closure.parse_imports(src)
        require(deps == e["project_imports"], f"older receipt import mismatch: {module}")
        for d in deps:
            visit(d)
        graph[module] = (src, obj, deps)
    for m in sorted(roots):
        visit(m)
    return graph

def compile_root(source, compiled, graph):
    module = source.stem
    relative = module_rel(module, ".lean")
    target = compiled / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)
    deps = closure.parse_imports(source)
    require(all(d in graph for d in deps), f"new root has missing imports: {set(deps)-graph.keys()}")
    obj = target.with_suffix(".olean")
    env = dict(os.environ, LEAN_PATH=str(compiled))
    log = target.with_suffix(".log")
    with log.open("w") as stream:
        run = subprocess.run(["lean", "-j1", "-o", obj.name, target.name],
                             cwd=compiled, env=env, stdout=stream, stderr=subprocess.STDOUT)
    print(log.read_text(), flush=True)
    run.check_returncode()
    graph[module] = (target, obj, deps)
    return log

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--run-ids", required=True, help="all completed join and branch producer runs")
    p.add_argument("--root", type=Path, default=HERE / "Raw46PackedRootSix.lean")
    a = p.parse_args()
    work = a.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    root = a.root.resolve()
    require(root.parent == HERE and root.is_file(), "root must be a tracked Raw46 proof module")
    root_imports = closure.parse_imports(root)
    complete = root.name == "Raw46PackedRootComplete.lean"
    require(root.name in {"Raw46PackedRootSix.lean", "Raw46PackedRootComplete.lean"},
            "unknown tracked parent proof root")
    if complete:
        predecessor_run, predecessor, predecessor_roots = SIX_RUN, SIX, SIX_ROOTS
        predecessor_theorem, predecessor_bound = "BB6.Agent12Raw46.cover_of_packed_four", 120000
        artifact_name, theorem_name = "raw46-packed-complete-root", "BB6.Agent12Raw46.cover"
    else:
        predecessor_run, predecessor, predecessor_roots = OLD_RUN, OLD, OLD_ROOTS
        predecessor_theorem, predecessor_bound = "BB6.Agent12Raw46.cover_of_four", 7014
        artifact_name, theorem_name = "raw46-packed-six-root", "BB6.Agent12Raw46.cover_of_packed_four"
    packed = {}
    for module in root_imports:
        match = re.fullmatch(r"Raw46Packed([01][LR][A-F])Join", module)
        if match:
            mv = match.group(1)
            require(mv in CYCLES, f"unknown packed child {mv}")
            packed[mv] = module
    require(packed and set(root_imports) <= predecessor_roots | {"Raw46RootAt"} | set(packed.values()),
            "unexpected parent proof imports")
    ids = a.run_ids.replace(",", " ").split()
    require(ids and len(ids) == len(set(ids)) and all(x.isdecimal() for x in ids), "invalid producer IDs")
    catalog = {}
    for rid in ids:
        meta, artifacts = list_artifacts(int(rid))
        for art in artifacts:
            name = art["name"]
            if any(name == f"raw46-packed-{mv}-joined" or
                   name in {f"raw46-packed-{mv}-k{k}" for k in branch_roster(mv)}
                   for mv in packed):
                require(name not in catalog, f"duplicate artifact producer: {name}")
                catalog[name] = (art, meta)
    _, old_artifacts = list_artifacts(predecessor_run)
    require(any(x["id"] == predecessor[0] and x.get("digest") == "sha256:"+predecessor[1] for x in old_artifacts),
            "older accepted compiled artifact not available with expected identity")
    old_meta = gh(f"{API}/runs/{predecessor_run}")
    require(old_meta["conclusion"] == "success", "older parent producer did not succeed")
    old_dir = work/"old"
    fetch_extract(work, *predecessor, old_dir)
    old = prior_graph(old_dir, predecessor_roots, predecessor_theorem, predecessor_bound, predecessor_run)
    if complete:
        require(sha(old["Raw46PackedRootSix"][0]) == sha(HERE/"Raw46PackedRootSix.lean"),
                "six-child predecessor source changed")

    for ident, digest, dirname in BASE:
        fetch_extract(work, ident, digest, work/dirname)
    base_dirs = [work/"packed", work/"accepted"/"tmp"/"a46-raw13", work/"bulkdeps"]
    require(all(x.is_dir() for x in base_dirs), "fixed dependency archive layout mismatch")
    producer_receipts = []
    def fetch_named(name, join=False):
        require(name in catalog, f"missing expected artifact {name}")
        art, meta = catalog[name]
        if join:
            require(meta["conclusion"] == "success", f"join producer failed: {meta['id']}")
        digest = art.get("digest", "").removeprefix("sha256:")
        folder = work/"artifacts"/name
        fetch_extract(work, art["id"], digest, folder)
        producer_receipts.append({"name": name, "run_id": meta["id"], "artifact_id": art["id"],
                                  "digest": art["digest"], "workflow_head_sha":meta["head_sha"]})
        return folder

    combined = {}
    def merge(graph, label):
        for module, (src, obj, deps) in graph.items():
            src_hash, obj_hash = sha(src), sha(obj)
            if module in combined:
                other, other_src, other_obj, other_deps, other_label = combined[module]
                require((src_hash, obj_hash, deps) == (other_src, other_obj, other_deps),
                        f"compiled identity collision at {module}: {other_label} vs {label}; "
                        f"source {other_src}/{src_hash}; object {other_obj}/{obj_hash}")
            else:
                combined[module] = ((src,obj),src_hash,obj_hash,deps,label)
    merge(old,"accepted old Covers")
    for mv, module in sorted(packed.items()):
        join = fetch_named(f"raw46-packed-{mv}-joined", join=True)
        join_root = one(join, module+".olean").parent
        pin = (join_root/"source-ref.txt").read_text().strip()
        require(re.fullmatch(r"[0-9a-f]{40}",pin), f"invalid source pin {mv}")
        roster = branch_roster(mv)
        require(json.loads((join_root/"branches.json").read_text()) == roster,
                f"{mv} join does not cover the complete exact branch roster")
        exact_axioms((join_root/(module+".log")).read_text(),
                     f"BB6.Agent12Raw46Packed{mv}.cover")
        common = one(join, "MixedListCut.olean").parent
        receipt_path = join_root/"branch-receipts.json"
        branch_receipts = json.loads(receipt_path.read_text()) if receipt_path.is_file() else {}
        expected_names = {f"raw46-packed-{mv}-k{k}" for k in roster}
        require(not branch_receipts or set(branch_receipts) == expected_names, "join branch receipt roster mismatch")
        if branch_receipts:
            pins = {v["source_ref"] for v in branch_receipts.values()}
            if pins != {pin}:
                common_ids = json.loads((join_root/"common-source-identities.json").read_text())
                require(common_ids["join_source_ref"] == pin and set(common_ids["branch_source_refs"]) == pins,
                        "mixed-source common identity receipt mismatch")
        branches = []
        for k in roster:
            branch_name = f"raw46-packed-{mv}-k{k}"
            branch = fetch_named(branch_name)
            prefix = f"R46{mv}K{k}Root"
            folder = one(branch, prefix+".olean").parent
            verify_sums(folder)
            branch_pin = pin
            if branch_receipts:
                rec = branch_receipts[branch_name]
                art, meta = catalog[branch_name]
                require(rec["artifact_id"] == art["id"] and rec["digest"] == art["digest"]
                        and rec["run_id"] == meta["id"], f"branch producer identity mismatch {mv}/{k}")
                branch_pin = rec["source_ref"]
            require((folder/"source-ref.txt").read_text().strip()==branch_pin, f"branch source pin mismatch {mv}/{k}")
            exact_axioms((folder/(prefix+".log")).read_text(), f"BB6.Agent12Packed.R46{mv}K{k}.cover")
            branches.append(folder)
        # In the join job, each branch directory was prepended in increasing
        # order, so its effective search order is decreasing branch index.
        graph = packed_graph(module,[join_root,*reversed(branches),common,*base_dirs])
        merge(graph,f"{mv} source-accepted packed join")
        print(f"PASS {mv}: exact {len(roster)} branch roster, {len(graph)} reachable modules, source {pin}",flush=True)

    compiled = work/"compiled"
    compiled.mkdir()
    graph = {}
    for m, ((src,obj),src_hash,obj_hash,deps,label) in combined.items():
        dest_src = compiled/module_rel(m,".lean")
        dest_obj = compiled/module_rel(m,".olean")
        dest_src.parent.mkdir(parents=True,exist_ok=True)
        # These immutable inputs are on the same local filesystem; hardlinks
        # avoid duplicating large proof banks in the runner's workspace.
        os.link(src,dest_src)
        os.link(obj,dest_obj)
        graph[m] = (dest_src,dest_obj,deps)
    if "Raw46RootAt" in root_imports and "Raw46RootAt" not in graph:
        compile_root(HERE/"Raw46RootAt.lean",compiled,graph)
    log = compile_root(root,compiled,graph)
    exact_axioms(log.read_text(),theorem_name)
    require("sorryAx" not in log.read_text() and "Lean.ofReduceBool" not in log.read_text(),
            "root axiom report contains an unapproved trust dependency")
    receipt = work/"producer-receipts.json"
    receipt.write_text(json.dumps({"older": {"run_id":predecessor_run,"artifact_id":predecessor[0],"digest":predecessor[1]},
                                  "base":BASE,"packed":producer_receipts},
                                 indent=2,sort_keys=True)+"\n")
    manifest = closure.build_manifest([root],{m:v[0] for m,v in graph.items()},
            {m:v[2] for m,v in graph.items()},compiled,"lean","Raw46 packed complete root" if complete else "Raw46 packed six-child root",
            [receipt,root,HERE/"Raw46RootAt.lean"],theorem_name,
            "1RB---_1RC---_0RD---_1LD0LC_------_------",120000,artifact_name)
    (work/"manifest.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
    print(f"PASS: {theorem_name}; {len(graph)} checked imported/source-compiled modules",flush=True)

if __name__ == "__main__":
    main()
