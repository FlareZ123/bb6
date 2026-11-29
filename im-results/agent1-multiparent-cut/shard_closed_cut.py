#!/usr/bin/env python3
"""Partition the *existing* closed-cut source tree; never change proof statements.

The shard plan is only a performance hint. The final source-closure compiler
resolves the whole selected root again, validates all precompiled identities,
and compiles every missing module, so a bad plan cannot certify a bad root.
"""
import argparse
import json
import re
from pathlib import Path


def make_plan(out: Path, parent: str, count: int):
    gen = out / "generated"
    prefix = parent.title()
    summary = json.loads((gen / "summary.json").read_text())
    assert summary["frontier_count"] == summary["frontier_mass"] == 0
    assert summary["parent_cover_emitted"] is True
    root = gen / (prefix + ".lean")
    assert root.is_file()
    sources = {p.stem: p for p in gen.glob("*.lean")}
    roots = []
    for kid in sorted(gen.glob(prefix + "Kid??.lean")):
        parts = sorted(gen.glob(kid.stem + "Part*.lean"))
        roots.extend(parts or [kid])
    assert len(roots) >= count, (len(roots), count)
    assert len({r.stem for r in roots}) == len(roots)
    # Weight generated dependencies only; the semantic core is common to all
    # shards. Prefer assignments that reuse already-selected heavy leaf modules.
    cache = {}
    def deps(name):
        if name not in cache:
            p = sources[name]
            imports = re.findall(r"^\s*import\s+(\S+)", p.read_text(), re.M)
            ds = {name}
            for mod in imports:
                if mod in sources:
                    ds.update(deps(mod))
            cache[name] = ds
        return cache[name]
    weights = {name: max(1, p.stat().st_size) for name, p in sources.items()}
    def weight(names):
        return sum(weights[n] for n in names)
    shards = [{"roots": [], "deps": set()} for _ in range(count)]
    for r in sorted(roots, key=lambda p: (-weight(deps(p.stem)), p.name)):
        d = deps(r.stem)
        i = min(range(count), key=lambda j: (
            weight(shards[j]["deps"] | d), len(shards[j]["roots"]), j))
        shards[i]["roots"].append(str(r.relative_to(Path.cwd())))
        shards[i]["deps"].update(d)
    assert all(s["roots"] for s in shards)
    for i, s in enumerate(shards):
        print(f"shard {i}: {len(s['roots'])} roots, {len(s['deps'])} generated modules, {weight(s['deps'])} source bytes")
        s["deps"] = sorted(s["deps"])
    return {"parent": parent, "root": str(root.relative_to(Path.cwd())),
            "shards": shards, "root_count": len(roots), "summary": summary}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("parent")
    p.add_argument("out", type=Path)
    p.add_argument("--shards", type=int, default=8)
    args = p.parse_args()
    plan = make_plan(args.out.resolve(), args.parent, args.shards)
    (args.out / "shards.json").write_text(json.dumps(plan, indent=2) + "\n")


if __name__ == "__main__":
    main()
