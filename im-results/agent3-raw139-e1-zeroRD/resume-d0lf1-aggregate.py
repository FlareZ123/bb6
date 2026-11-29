#!/usr/bin/env python3
"""Consume the authenticated interrupted aggregate checkpoint, without replay.

Only source-accepted manifest objects are reused. The 22 spine-only modules
are recompiled from the separately pinned source bundle, and the repaired
aggregate root is compiled from the tracked source.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import lean_compile_closure as closure

BASE_MANIFEST_SHA256 = "433a768e05998c410baa01813ae2ce873ad20ca35461b0a53145edc065f1e851"
SPINE_MANIFEST_SHA256 = "5b120da8fc4891ea15ff4339b04755bf550107043328243580de23153f31a813"
ROOT_SOURCE_SHA256 = "a058f0b085671329ffdbfe120c8510fd510ca90bc9184c155452d59c92bffcbd"
THEOREM = "BB6.Agent3D0LF1Aggregate.parent_champion_cover"
PARENT = "[7,24,11,24,14,24,22,16,24,13,24,24]"


def sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require_sha(path: Path, expected: str) -> None:
    actual = sha(path)
    if actual != expected:
        raise ValueError(f"hash mismatch: {path}: {actual} != {expected}")


def module_path(directory: Path, module: str, extension: str) -> Path:
    parts = module.split(".")
    if not all(parts) or any("/" in p or "\\" in p for p in parts):
        raise ValueError(f"invalid module: {module}")
    return directory.joinpath(*parts).with_suffix(extension)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("spine_bundle", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    checkpoint = args.checkpoint.resolve()
    spine = args.spine_bundle.resolve()
    output = args.output.resolve()
    base_path = checkpoint / "d0lf1-merged" / "manifest.json"
    spine_path = spine / "source-manifest.json"
    objects = checkpoint / "d0lf1-parent" / "compiled"
    require_sha(base_path, BASE_MANIFEST_SHA256)
    require_sha(spine_path, SPINE_MANIFEST_SHA256)
    base = json.loads(base_path.read_text())
    additional = json.loads(spine_path.read_text())["modules"]
    by_name = {row["module"]: row for row in base["modules"]}
    if len(by_name) != 1593 or len(base["modules"]) != 1593:
        raise ValueError("unexpected accepted module population")
    if len(additional) != 80 or len(set(additional) - by_name.keys()) != 22:
        raise ValueError("unexpected spine source population")

    # Select these particular byte-identified sources rather than a
    # same-basename tracked or generated proposal from a different revision.
    for name, row in by_name.items():
        source = module_path(objects, name, ".lean")
        object_path = module_path(objects, name, ".olean")
        if row["olean_path"] != str(object_path.relative_to(objects)):
            raise ValueError(f"unexpected object path: {name}")
        require_sha(source, row["source_sha256"])
        require_sha(object_path, row["olean_sha256"])
        if closure.parse_imports(source) != row["project_imports"]:
            raise ValueError(f"ordered import mismatch: {name}")
        closure.OVERRIDES[name] = str(source)

    for name, row in additional.items():
        source = module_path(spine / "sources", name, ".lean")
        require_sha(source, row["sha256"])
        if closure.parse_imports(source) != row["imports"]:
            raise ValueError(f"spine import mismatch: {name}")
        if name in by_name:
            if row["sha256"] != by_name[name]["source_sha256"]:
                raise ValueError(f"spine and accepted object source differ: {name}")
        else:
            closure.OVERRIDES[name] = str(source)

    root = Path(__file__).with_name("Raw139D0LF1Aggregate.lean")
    require_sha(root, ROOT_SOURCE_SHA256)
    output.mkdir(parents=True, exist_ok=True)
    manifest = output / "manifest.json"
    closure.compile_closure(
        roots=[root],
        workdir=output / "compiled",
        jobs=2,
        lean=args.lean,
        extra_source_roots=[objects, spine / "sources"],
        manifest_path=manifest,
        label="Raw139 E1=0RD/D0=1LF unconditional parent Cover",
        theorem=THEOREM,
        parent_table=PARENT,
        artifact_name="agent3-raw139-d0lf1-parent-cover-source",
        precompiled_manifest_path=base_path,
        precompiled_dir=objects,
        provenance_inputs=[base_path, spine_path, Path(__file__)],
    )
    result = json.loads(manifest.read_text())
    if result["module_count"] != 1616:
        raise ValueError(f"unexpected compiled closure size: {result['module_count']}")
    if result["precompiled_core"]["reused_module_count"] != 1593:
        raise ValueError("not all exact source-accepted objects were reused")
    print("Authenticated 1593 reused modules; rebuilt 22 spine modules and aggregate root")


if __name__ == "__main__":
    main()
