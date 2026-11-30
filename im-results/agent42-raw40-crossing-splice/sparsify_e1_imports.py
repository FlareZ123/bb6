#!/usr/bin/env python3
"""Give each generated Raw40 E1 tree part only its exact compact proof imports.

The existing generator imports every compact proof into Base, so even a small
tree branch depends on hundreds of unrelated nonhalting certificates. This
transformation changes import lines only. Original definitions, canonical
checker calls, literal tables and final all_quotient theorem are untouched.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def sparsify(family: str, child: str) -> None:
    stem = f"Raw40A{family}E1{child}"
    out = ROOT / "e1" / family / child / "shards"
    manifest_path = out / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    spec = json.loads((ROOT / f"e1-{family}-{child}-discovery.json").read_text())
    expected = {v["id"] for v in spec["compact"]}
    assert len(expected) == len(spec["compact"])
    assert expected, "sparse import transform is only needed for compact certificates"
    modules = {i: f"{stem}CompactM{i}" for i in expected}
    for module in modules.values():
        assert (ROOT / f"{module}.lean").is_file(), module

    base = ROOT / f"{stem}Base.lean"
    src = base.read_text()
    aggregate = f"import {stem}Compact\n"
    assert src.count(aggregate) == 1
    base.write_text(src.replace(aggregate, ""))
    (out / base.name).write_text(base.read_text())

    reference = re.compile(rf"\bBB6\.Agent19Raw40\.{stem}Compact\.M(\d+)\.")
    seen: set[int] = set()
    records = []
    for row in manifest:
        module = row[0]
        path = ROOT / f"{module}.lean"
        text = path.read_text()
        ids = {int(i) for i in reference.findall(text)}
        assert ids <= expected, (module, ids - expected)
        if ids:
            assert module.startswith(stem + "Part"), module
            assert not (seen & ids), (module, seen & ids)
            seen.update(ids)
            imports = "".join(f"import {modules[i]}\n" for i in sorted(ids))
            text = imports + text
            path.write_text(text)
            (out / path.name).write_text(text)
        deps = re.findall(r"^import (\S+)$", text, re.M)
        row[1] = deps
        records.append({"module": module, "compact_ids": sorted(ids)})
    assert seen == expected, sorted(expected - seen)
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    (out / "sparse-imports.json").write_text(json.dumps({
        "family": family,
        "child": child,
        "compact_count": len(expected),
        "parts": records,
    }, indent=2) + "\n")
    print(f"PASS: {stem}: {len(expected)} compact imports assigned to exact tree parts")


if __name__ == "__main__":
    assert len(sys.argv) == 3
    sparsify(*sys.argv[1:])
