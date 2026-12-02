#!/usr/bin/env python3
"""Shard the exact generated Raw133 E0=0RD/D1=1RD source closure.

The partition is only a scheduling hint. Each worker compiles the exact
transitive imports, and the final compiler checks the original closed cut and
a separately transcribed literal receiver. No discovery result is an axiom.
"""
from __future__ import annotations

import argparse
import functools
import json
import re
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "tools"))
import lean_compile_closure as lc

PARENT = "raw133_0rd_1rd"
PREFIX = "Raw133_0Rd_1Rd"
LITERAL = "1RB---1RC---0RD---1LE1RD0RD---------"
A1 = REPO / "im-results/agent1-multiparent-cut"
OUT = A1 / ("run-" + PARENT)
RECEIVER = Path(__file__).with_name("Raw133OneRdAccepted.lean")
THEOREM = "BB6.Agent17Raw133OneRdAccepted.cover"
SHARDS = 8
PLAN = Path("/tmp/raw133-1rd-prepared/plan.json")
SHARD_DIR = Path("/tmp/raw133-1rd-shard")
FINAL_DIR = Path("/tmp/raw133-1rd-final")
MERGED = Path("/tmp/raw133-1rd-merged")
SHARD_INPUT = Path("/tmp/raw133-1rd-shards")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def verify_summary():
    summary = json.loads((OUT / "generated/summary.json").read_text())
    cfg = json.loads((A1 / "parents.json").read_text())[PARENT]
    require(cfg["table"] == LITERAL and cfg["bound"] == 1000
            and summary["table"] == LITERAL and summary["parent"] == PARENT,
            "wrong exact parent or weighted bound")
    require(summary["frontier_count"] == 0 and summary["frontier_mass"] == 0
            and summary["parent_cover_emitted"] is True,
            "not a complete generated closed cut")


def partition(frontier, ancestors, weights, n):
    """Greedy dependency-aware balancing; deterministic, no proof significance."""
    def weight(nodes):
        return sum(weights[node] for node in nodes)

    ordered = sorted(frontier, key=lambda x: (-weight(ancestors(x)), x))
    require(len(ordered) >= n, "fewer independent roots than shards")
    common = set.intersection(*(set(ancestors(x)) for x in ordered))
    union = set.union(*(set(ancestors(x)) for x in ordered))
    # Headroom lets related roots share expensive leaf modules, while capping
    # the projected closure size. All roots remain in exactly one shard.
    limit = max(weight(ancestors(ordered[0])),
                weight(common) + (6 * weight(union - common) + 5*n - 1) // (5*n))
    bins = [set() for _ in range(n)]
    roots = [[] for _ in range(n)]
    for k, node in enumerate(ordered):
        deps = ancestors(node)
        empty = [j for j in range(n) if not roots[j]]
        if len(ordered) - k == len(empty):
            choices = empty
        else:
            choices = [j for j in range(n) if weight(bins[j] | deps) <= limit]
        if choices:
            i = min(choices, key=lambda j: (
                weight(deps - bins[j]), weight(bins[j] | deps), j))
        else:
            i = min(range(n), key=lambda j: (
                weight(bins[j] | deps), weight(deps - bins[j]), j))
        bins[i].update(deps)
        roots[i].append(node)
    require(all(roots), "empty shard: reduce shard count or change frontier")
    return roots, bins


def make_plan():
    verify_summary()
    index = lc.module_index()
    paths = {}
    graph = {}
    active = set()

    def visit(name, explicit=None):
        require(name not in active, f"cyclic module {name}")
        if name in paths:
            return
        path = explicit if explicit is not None else lc.resolve_source(name, index)
        paths[name] = path.resolve()
        active.add(name)
        graph[name] = lc.parse_imports(path)
        for dep in graph[name]:
            visit(dep)
        active.remove(name)

    visit(RECEIVER.stem, RECEIVER)
    require(PREFIX in graph, "missing generated parent import")

    @functools.lru_cache(maxsize=None)
    def ancestors(name):
        return frozenset({name}).union(*(ancestors(dep) for dep in graph[name]))

    # Keep only the parent and large first-hole joins for the last stage.
    # Small child roots and every generated part are independently schedulable.
    final = {RECEIVER.stem, PREFIX}
    for child in graph[PREFIX]:
        if re.fullmatch(PREFIX + r"Kid\d\d", child) and any(
            re.fullmatch(child + r"Part\d+", dep) for dep in graph[child]
        ):
            final.add(child)
    frontier = {dep for node in final for dep in graph[node] if dep not in final}
    frontier = {node for node in frontier if not any(
        node != other and node in ancestors(other) for other in frontier)}
    weights = {node: 1 + paths[node].stat().st_size // 4096 for node in graph}
    roots, bins = partition(frontier, ancestors, weights, SHARDS)
    covered = set().union(*bins)
    require(covered.isdisjoint(final), "partition swallowed a final-stage root")
    require(covered | final == set(graph), "partition does not cover the source graph")
    modules = {
        node: {"path": str(paths[node].relative_to(REPO)),
               "sha256": lc.sha256_file(paths[node]), "imports": graph[node]}
        for node in sorted(graph)
    }
    plan = {
        "source_revision": lc.git_revision(REPO),
        "parent_table": LITERAL, "weighted_bound": 1000,
        "modules": modules,
        "shards": [{"index": i, "roots": sorted(roots[i]), "modules": sorted(bins[i]),
                    "estimated_weight": sum(weights[m] for m in bins[i])}
                   for i in range(SHARDS)],
        "final": sorted(final),
    }
    PLAN.parent.mkdir(parents=True, exist_ok=True)
    PLAN.write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n")
    print(f"partitioned {len(graph)} modules; {len(final)} final-stage joins; "
          f"{sum(map(len, bins)) - len(covered)} duplicated shard dependencies")
    for s in plan["shards"]:
        print(f"shard {s['index']}: {len(s['roots'])} roots, {len(s['modules'])} modules, "
              f"estimated weight {s['estimated_weight']}")


def load_plan():
    verify_summary()
    plan = json.loads(PLAN.read_text())
    require(plan["source_revision"] == lc.git_revision(REPO), "source revision changed")
    require(plan["parent_table"] == LITERAL and plan["weighted_bound"] == 1000,
            "wrong plan literal or score")
    require([s["index"] for s in plan["shards"]] == list(range(SHARDS)), "wrong shard roster")
    for node, entry in plan["modules"].items():
        path = REPO / entry["path"]
        require(path.is_file() and lc.sha256_file(path) == entry["sha256"]
                and lc.parse_imports(path) == entry["imports"], f"source mismatch: {node}")
    return plan


def run_logged(args, log):
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("w") as stream:
        process = subprocess.Popen([str(x) for x in args], cwd=REPO, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, bufsize=1)
        assert process.stdout is not None
        for line in process.stdout:
            print(line, end="", flush=True)
            stream.write(line)
            stream.flush()
        require(process.wait() == 0, f"command failed, see {log}")


def check_manifest(path, plan, expected):
    manifest = json.loads(path.read_text())
    require(manifest["proof_source_revision"] == plan["source_revision"],
            f"wrong source revision in {path}")
    require("4.36.0-rc2" in manifest["lean_version"], "wrong Lean toolchain")
    items = manifest["modules"]
    entries = {item["module"]: item for item in items}
    require(len(entries) == len(items) == manifest["module_count"]
            and set(entries) == set(expected), f"module roster mismatch in {path}")
    for node, entry in entries.items():
        pin = plan["modules"][node]
        require(entry["source_sha256"] == pin["sha256"]
                and entry["project_imports"] == pin["imports"],
                f"manifest source or imports differ: {node}")
    return manifest


def axiom_reports(log):
    reports = {}
    for name, profile in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        axioms = {x.strip() for x in profile.split(",") if x.strip()}
        require(axioms <= ALLOWED, f"nonstandard axioms for {name}: {axioms - ALLOWED}")
        reports[name] = axioms
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        reports[name] = set()
    return reports


def compile_args(dest, roots, plan, artifact):
    return [sys.executable, REPO / "tools/lean_compile_closure.py",
            "--workdir", dest / "compiled", "--jobs", "2",
            "--manifest", dest / "manifest.json", "--artifact-name", artifact,
            "--provenance-input", PLAN, *[REPO / plan["modules"][m]["path"] for m in roots]]


def compile_shard(i):
    plan = load_plan()
    spec = plan["shards"][i]
    run_logged(compile_args(SHARD_DIR, spec["roots"], plan, f"raw133-1rd-shard-{i}"),
               SHARD_DIR / "compile.log")
    check_manifest(SHARD_DIR / "manifest.json", plan, spec["modules"])
    axiom_reports((SHARD_DIR / "compile.log").read_text())
    print(f"PASS exact shard {i}")


def assemble():
    plan = load_plan()
    for spec in plan["shards"]:
        folder = SHARD_INPUT / f"raw133-1rd-shard-{spec['index']}"
        check_manifest(folder / "manifest.json", plan, spec["modules"])
        axiom_reports((folder / "compile.log").read_text())
    subprocess.run([sys.executable, str(REPO / "tools/merge_lean_closure_manifests.py"),
                    str(SHARD_INPUT), "--output-dir", str(MERGED / "compiled"),
                    "--manifest", str(MERGED / "manifest.json"),
                    "--expected-manifests", str(SHARDS), "--hardlink"], check=True, cwd=REPO)
    reused = set().union(*(set(s["modules"]) for s in plan["shards"]))
    args = compile_args(FINAL_DIR, [RECEIVER.stem], plan, "raw133-1rd-closed-cover")
    args.extend(["--precompiled-manifest", MERGED / "manifest.json",
                 "--precompiled-dir", MERGED / "compiled", "--theorem", THEOREM,
                 "--parent-table", LITERAL, "--weighted-bound", "1000"])
    run_logged(args, FINAL_DIR / "compile.log")
    manifest = check_manifest(FINAL_DIR / "manifest.json", plan, plan["modules"])
    require(set(manifest["precompiled_core"]["reused_modules"]) == reused,
            "final stage did not consume the exact shard union")
    reports = axiom_reports((FINAL_DIR / "compile.log").read_text())
    generated_ns = "BB6.Agent1" + PREFIX
    expected = {THEOREM, "BB6.Agent17Raw133OneRdAccepted.child_cover",
                generated_ns + ".parent_cover", generated_ns + ".frontier_count",
                generated_ns + ".frontier_mass"}
    require(expected <= reports.keys(), f"missing exact final axiom targets {expected - reports.keys()}")
    print("PASS complete original-source Raw133 E0=0RD D1=1RD Cover at WeightedBound 1000")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=["plan", "shard", "assemble"])
    parser.add_argument("--index", type=int, choices=range(SHARDS))
    args = parser.parse_args()
    if args.stage == "plan":
        make_plan()
    elif args.stage == "shard":
        require(args.index is not None, "shard requires index")
        compile_shard(args.index)
    else:
        assemble()


if __name__ == "__main__":
    main()
