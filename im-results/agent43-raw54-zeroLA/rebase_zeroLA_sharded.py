#!/usr/bin/env python3
"""Parallel replay of the expensive accepted 1RA child against the 0LA anchor.

The old theorem is NOT used as a new proof: the selected original source
closure is rebuilt in independent top-level subtree jobs, then the exact
original root is compiled with only identity-compatible cached objects.
"""
import argparse
import json
import os
import re
from pathlib import Path
import compose_zeroLA as cz

MOVE = "1RA"
RUNS = {"0LA": "46212976979", MOVE: "46300689735"}
MOD = cz.module(MOVE)
LABEL = "Raw54 zero-LA 1RA rebase shard"

def source(base, module):
    return base / (module.replace(".", "/") + ".lean")

def manifest(base):
    return json.loads((base / "manifest.json").read_text())

def plan(base, count):
    cache = {e["module"] for e in manifest(base)["modules"]}
    roots = sorted(set(cz.lc.parse_imports(source(base, MOD))))
    # Only independently importable top-level cut branches are sharded.
    # Shared helper imports are replayed as needed by the final root.
    roots = [r for r in roots if re.fullmatch(re.escape(MOD) + r"_\d{2}", r)]
    assert len(roots) >= count, roots
    memo = {}
    def misses(n):
        if n in cache:
            return set()
        if n not in memo:
            result = {n}
            for d in cz.lc.parse_imports(source(base, n)):
                result |= misses(d)
            memo[n] = result
        return memo[n]
    # Longest estimated branch first; source size is only a scheduling
    # heuristic and never affects theorem selection or proof correctness.
    weights = {r: sum(source(base, n).stat().st_size for n in misses(r)) for r in roots}
    groups = [[] for _ in range(count)]
    loads = [0] * count
    for r in sorted(roots, key=lambda x: (-weights[x], x)):
        i = min(range(count), key=lambda j: (loads[j], len(groups[j]), j))
        groups[i].append(r)
        loads[i] += max(weights[r], 1)
    assert sorted(r for g in groups for r in g) == roots
    assert all(groups)
    print("Shard plan:", json.dumps(list(zip(groups, loads))), flush=True)
    return groups

def add_shards(base, receipts, run, groups):
    original = manifest(base)
    variants = {}
    for e in original["modules"]:
        variants.setdefault(e["module"], []).append((e, base / e["olean_path"]))
    paths = []
    revisions = set(original["source_revisions"])
    for i, roots in enumerate(groups):
        found = list((receipts / str(i)).rglob("manifest.json"))
        assert len(found) == 1, (i, found)
        path = found[0]
        paths.append(path)
        m = json.loads(path.read_text())
        assert m["schema_version"] == 1
        assert str(m["workflow"]["run_id"]) == run
        assert m["label"] == f"{LABEL} {i}/{len(groups)}"
        assert m["lean_version"] == original["lean_version"]
        assert m["lean_binary"]["sha256"] == original["lean_binary"]["sha256"]
        assert {e["module"]: e["source_sha256"] for e in m["roots"]} == {
            r: cz.lc.sha256_file(source(base, r)) for r in roots
        }, (i, roots, m["roots"])
        own = {e["module"]: e for e in m["modules"]}
        assert len(own) == len(m["modules"])
        assert set(roots) <= set(own)
        revisions.update(m["source_revisions"])
        revisions.add(m["proof_source_revision"])
        for n, e in own.items():
            deps = [{"module": d, "identity": own[d]["module_identity_sha256"]}
                    for d in sorted(e["project_imports"])]
            assert cz.digest(deps) == e["import_closure_sha256"], n
            identity = {k:e[k] for k in ("module", "source_sha256", "project_imports",
                                         "olean_sha256", "import_closure_sha256")}
            assert cz.digest(identity) == e["module_identity_sha256"], n
            assert e["olean_path"] == n.replace(".", "/") + ".olean", n
            obj = path.parent / e["olean_path"]
            assert cz.lc.sha256_file(source(path.parent, n)) == e["source_sha256"], n
            assert cz.lc.sha256_file(source(base, n)) == e["source_sha256"], n
            assert cz.lc.parse_imports(source(base, n)) == e["project_imports"], n
            assert cz.lc.sha256_file(obj) == e["olean_sha256"], n
            variants.setdefault(n, []).append((e, obj))
        print("Authenticated shard", i, len(own), "modules", flush=True)

    # Reconstruct a dependency-closed cache for the actual original root.
    # Never select an object just because its source text matches: every
    # imported module identity must match the selected transitive closure.
    selected, done = {}, set()
    def visit(n):
        if n in done:
            return
        deps = cz.lc.parse_imports(source(base, n))
        for d in deps:
            visit(d)
        if all(d in selected for d in deps):
            expected = cz.digest([{"module":d, "identity":selected[d][0]["module_identity_sha256"]}
                                  for d in sorted(deps)])
            for e, obj in variants.get(n, []):
                if e["import_closure_sha256"] == expected:
                    selected[n] = (e, obj)
                    break
        done.add(n)
    visit(MOD)
    for n, (e, obj) in selected.items():
        dest = base / e["olean_path"]
        if obj.resolve() != dest.resolve():
            dest.unlink(missing_ok=True)
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.link(obj, dest)
    entries = [selected[n][0] for n in sorted(selected)]
    original.update(modules=entries, module_count=len(entries),
                    source_revisions=sorted(revisions))
    (base / "manifest.json").write_text(json.dumps(original, sort_keys=True, indent=2) + "\n")
    print("Final exact-root cache:", len(selected), "replay remaining:", len(done)-len(selected), flush=True)
    return paths

def main():
    p = argparse.ArgumentParser()
    p.add_argument("inputs", type=Path)
    p.add_argument("merged", type=Path)
    p.add_argument("work", type=Path)
    p.add_argument("--count", type=int, default=4)
    p.add_argument("--shard", type=int)
    p.add_argument("--receipts", type=Path)
    p.add_argument("--run")
    a = p.parse_args()
    inputs, merged, work = (x.resolve() for x in (a.inputs, a.merged, a.work))
    assert 2 <= a.count <= 12
    assert (a.shard is None) != (a.receipts is None)
    cz.merge(inputs, RUNS, merged, anchor_override="0LA")
    groups = plan(merged, a.count)
    provenance = [Path(__file__), Path(cz.__file__)]
    if a.shard is not None:
        assert 0 <= a.shard < a.count
        roots = [source(merged, n) for n in groups[a.shard]]
        label = f"{LABEL} {a.shard}/{a.count}"
        claim = {}
    else:
        assert a.run and a.run.isdecimal()
        provenance += add_shards(merged, a.receipts.resolve(), a.run, groups)
        roots = [source(merged, MOD)]
        label = "Raw54 zero-LA rebased 1RA (sharded replay)"
        claim = dict(theorem=cz.NS + MOD + ".bound",
                     parent_table=cz.PARENT.replace("---0LA", MOVE + "0LA"),
                     weighted_bound=100000, artifact_name="raw54-zero-la-" + MOVE)
    for src in merged.rglob("*.lean"):
        cz.lc.OVERRIDES[".".join(src.relative_to(merged).with_suffix("").parts)] = str(src)
    cz.lc.compile_closure(roots=roots, workdir=work, jobs=3, lean="lean",
        extra_source_roots=[merged], manifest_path=work / "manifest.json",
        label=label, provenance_inputs=provenance,
        precompiled_manifest_path=merged / "manifest.json", precompiled_dir=merged,
        **claim)

if __name__ == "__main__":
    main()
