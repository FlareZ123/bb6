#!/usr/bin/env python3
"""Compile one dependency-closed shard of a generated Raw30 proof DAG.

The generated root module is deliberately not compiled here. Each shard builds
only a deterministic set of subtrees plus their complete import closure. Merge
all shard .olean artifacts into a freshly regenerated proof/ directory, then
run the original build_dag.py to compile the remaining internal nodes and root.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path

from dag_partition import partition


def imports(path: Path) -> set[str]:
    out: set[str] = set()
    for line in path.read_text().splitlines():
        if line.startswith("import "):
            fields = line.split()
            if len(fields) >= 2:
                out.add(fields[1])
    return out


def main() -> int:
    if len(sys.argv) not in (5, 6):
        raise SystemExit(
            "usage: build_dag_shard.py PROOF_DIR JOBS SHARD_INDEX SHARD_COUNT [TARGET_MODULES]"
        )
    proof = Path(sys.argv[1]).resolve()
    workers = int(sys.argv[2])
    shard_index = int(sys.argv[3])
    shard_count = int(sys.argv[4])
    target = int(sys.argv[5]) if len(sys.argv) == 6 else 500
    if workers < 1 or shard_count < 1 or not 0 <= shard_index < shard_count or target < 1:
        raise SystemExit("invalid workers/shard index/count/target")

    os.chdir(proof)
    manifest = json.loads(Path("modules.json").read_text())
    certs = list(manifest["certs"])
    trees = [row[0] for row in manifest["trees"]]
    modules = certs + trees
    known = set(modules)
    root = manifest["root"]
    missing = [m for m in modules if not Path(m + ".lean").is_file()]
    if missing:
        raise SystemExit(f"missing generated Lean sources: {missing[:10]}")

    need = {m: imports(Path(m + ".lean")) & known for m in modules}
    plan = partition(proof, shard_count, target)
    shard = plan["shards"][shard_index]
    selected = set(shard["selected_modules"])
    plan.update({
        "source_ref": os.environ.get("SOURCE_REF", ""),
        "branch": os.environ.get("CHILD", ""),
        "compact": os.environ.get("COMPACT", ""),
        "shard_index": shard_index,
        "selected_modules": sorted(selected),
    })
    Path("shard-plan.json").write_text(json.dumps(plan, indent=2) + "\n")
    print(
        f"SHARD_PLAN index={shard_index}/{shard_count} target={target} "
        f"frontier={plan['frontier_count']} selected={len(selected)} "
        f"deferred={len(plan['deferred_modules'])} roots={shard['roots']}",
        flush=True,
    )
    if os.environ.get("SHARD_PLAN_ONLY") == "1":
        return 0
    if not selected:
        print(f"SHARD_EMPTY index={shard_index}/{shard_count}", flush=True)
        return 0

    env = os.environ.copy()
    env["LEAN_PATH"] = ".:..:../deps"
    done = {m for m in selected if Path(m + ".olean").is_file()}
    pending = selected - done
    print(f"SHARD_RESUME existing={len(done)} pending={len(pending)}", flush=True)

    def compile_one(module: str):
        return subprocess.run(
            ["lean", "-o", module + ".olean", module + ".lean"],
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )

    running = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or running:
            ready = sorted(m for m in pending if need[m] <= done)
            while ready and len(running) < workers:
                module = ready.pop(0)
                pending.remove(module)
                running[pool.submit(compile_one, module)] = module
            if not running:
                blocked = sorted(pending)[:20]
                raise SystemExit(f"DAG deadlock in shard {shard_index}: {blocked}")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                module = running.pop(future)
                result = future.result()
                if result.returncode != 0:
                    print(result.stdout, flush=True)
                    Path(module + ".olean").unlink(missing_ok=True)
                    raise SystemExit(f"Lean failed in shard {shard_index}: {module}")
                done.add(module)
                print(
                    f"SHARD_COMPILED index={shard_index}/{shard_count} "
                    f"module={module} done={len(done)}/{len(selected)}",
                    flush=True,
                )

    print(
        f"SHARD_COMPLETE index={shard_index}/{shard_count} "
        f"modules={len(selected)} roots={len(shard['roots'])}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
