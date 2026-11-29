#!/usr/bin/env python3
"""Build a conflict-checked precompiled directory for a Raw11 batch consumer.

Selected parent artifacts are authenticated against their source-closure manifests.
Same-named module disagreements are quarantined rather than delegated to LEAN_PATH order.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
from pathlib import Path
from typing import Any

CERT_DIRS = {"raw11-certified", "coarse-certified", "certified", "build", "lean-export"}
SOURCE_DIRS = {"raw11-generated", "coarse-generated"}


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def parse_map(items: list[str], label: str) -> dict[str, str]:
    result: dict[str, str] = {}
    for item in items:
        if "=" not in item:
            raise SystemExit(f"{label} must use KEY=VALUE: {item}")
        key, value = item.split("=", 1)
        result[key] = value
    return result


def module_path(module: str, suffix: str = "") -> Path:
    return Path(*module.split(".")).with_suffix(suffix)


def table_code(table: str) -> int:
    tokens: list[str] = []
    for group in table.strip().split("_"):
        if len(group) % 3:
            raise ValueError(f"invalid three-character table group: {group!r}")
        tokens.extend(group[i:i + 3] for i in range(0, len(group), 3))
    if len(tokens) != 12:
        raise ValueError(f"expected 12 transition slots, got {len(tokens)} in {table!r}")
    code = 0
    for token in tokens:
        if token == "---":
            slot = 24
        elif token in {"...", "HAL"}:
            slot = 25
        else:
            match = re.fullmatch(r"([01])([LR])([A-F])", token)
            if not match:
                raise ValueError(f"unrecognized transition token: {token!r}")
            write, direction, state = match.groups()
            slot = 4 * (ord(state) - ord("A")) + 2 * int(write) + int(direction == "R")
        code = 26 * code + slot
    return code


def manifest_olean_path(certified: Path, raw: str) -> Path:
    p = Path(raw)
    if p.is_absolute():
        parts = list(p.parts)
        positions = [i for i, part in enumerate(parts) if part in CERT_DIRS]
        p = Path(*parts[max(positions) + 1:]) if positions else Path(p.name)
    elif p.parts and p.parts[0] == certified.name:
        p = Path(*p.parts[1:])
    return certified / p


def add_candidate(
    candidates: dict[str, dict[str, list[dict[str, Any]]]],
    module: str,
    kind: str,
    path: Path,
    origin: str,
    identity: str | None = None,
    expected_hash: str | None = None,
) -> None:
    if not path.is_file():
        return
    digest = sha256(path)
    if expected_hash and digest != expected_hash:
        raise ValueError(
            f"manifest hash mismatch for {module}.{kind}: "
            f"{path} has {digest}, expected {expected_hash}"
        )
    candidates.setdefault(module, {"source": [], "olean": []})[kind].append({
        "path": str(path),
        "sha256": digest,
        "origin": origin,
        "identity": identity,
    })


def process_manifest(
    manifest_path: Path,
    candidates: dict[str, dict[str, list[dict[str, Any]]]],
    origin: str,
    required: bool = False,
) -> dict[str, Any]:
    manifest = json.loads(manifest_path.read_text())
    if not isinstance(manifest.get("modules"), list):
        if required:
            raise ValueError(f"manifest has no modules list: {manifest_path}")
        return {}
    certified = manifest_path.parent
    for entry in manifest["modules"]:
        module = entry["module"]
        src = certified / module_path(module, ".lean")
        obj = manifest_olean_path(
            certified, entry.get("olean_path", module_path(module, ".olean").as_posix())
        )
        identity = entry.get("module_identity_sha256")
        source_hash = entry.get("source_sha256")
        object_hash = entry.get("olean_sha256")
        if not src.is_file() or not obj.is_file():
            if required:
                raise ValueError(f"parent manifest module files missing: {module} in {certified}")
            continue
        add_candidate(candidates, module, "source", src, origin, identity, source_hash)
        add_candidate(candidates, module, "olean", obj, origin, identity, object_hash)
    return manifest


def scan_artifact_root(
    root: Path,
    candidates: dict[str, dict[str, list[dict[str, Any]]]],
    seen_manifests: set[Path],
    allowed_toolchain: tuple[str, str],
) -> None:
    for manifest_path in root.rglob("manifest.json"):
        if manifest_path in seen_manifests:
            continue
        try:
            data = json.loads(manifest_path.read_text())
        except Exception:
            continue
        if not isinstance(data.get("modules"), list):
            continue
        toolchain = (
            str(data.get("lean_version")),
            str(data.get("lean_binary", {}).get("sha256")),
        )
        if toolchain != allowed_toolchain:
            continue
        process_manifest(manifest_path, candidates, str(manifest_path), required=False)
        seen_manifests.add(manifest_path)

    # Generated source copies are useful for rebuilding quarantined objects.
    # OLean files are imported only from manifests that authenticate their source/object pair.
    for base in root.rglob("*"):
        if not base.is_dir() or base.name not in SOURCE_DIRS:
            continue
        for path in base.rglob("*.lean"):
            rel = path.relative_to(base)
            module = ".".join(rel.with_suffix("").parts)
            add_candidate(candidates, module, "source", path, str(base))


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--parent", action="append", default=[], help="ID=artifact-root")
    parser.add_argument("--expected-revision", action="append", default=[], help="ID=git-sha")
    parser.add_argument("--run-id", action="append", default=[], help="ID=workflow-run-id")
    parser.add_argument("--artifact-id", action="append", default=[], help="ID=artifact-id")
    parser.add_argument("--artifact-root", action="append", default=[])
    parser.add_argument("--out-dir", required=True)
    parser.add_argument("--receipt", required=True)
    args = parser.parse_args()

    parents = parse_map(args.parent, "--parent")
    revisions = parse_map(args.expected_revision, "--expected-revision")
    run_ids = parse_map(args.run_id, "--run-id")
    artifact_ids = parse_map(args.artifact_id, "--artifact-id")
    expected_ids = {"61", "66", "69"}
    if set(parents) != expected_ids or set(revisions) != expected_ids:
        raise SystemExit("exactly parents/revisions 61, 66 and 69 are required")

    candidates: dict[str, dict[str, list[dict[str, Any]]]] = {}
    parent_records: dict[str, Any] = {}
    parent_manifests: list[Path] = []
    toolchains: set[tuple[str, str]] = set()
    bounds: dict[str, int] = {}
    root_modules = {f"Agent5Raw11Extra{i}" for i in expected_ids}

    for parent_id in sorted(expected_ids):
        root = Path(parents[parent_id])
        selected = None
        expected_theorem = f"BB6.Agent5Raw11Extra{parent_id}.cover"
        for candidate in root.rglob("manifest.json"):
            try:
                m = json.loads(candidate.read_text())
            except Exception:
                continue
            if m.get("claim", {}).get("theorem") == expected_theorem:
                selected = candidate
                break
        if selected is None:
            raise SystemExit(f"no exact parent manifest for {parent_id} under {root}")
        manifest = json.loads(selected.read_text())
        if manifest.get("proof_source_revision") != revisions[parent_id]:
            raise SystemExit(
                f"parent {parent_id} source revision mismatch: "
                f"{manifest.get('proof_source_revision')} != {revisions[parent_id]}"
            )
        claim = manifest.get("claim", {})
        bound = int(claim["weighted_bound"])
        table = str(claim["parent_table"])
        code = table_code(table)
        root_module = f"Agent5Raw11Extra{parent_id}"
        root_entry = next((x for x in manifest["modules"] if x.get("module") == root_module), None)
        if root_entry is None:
            raise SystemExit(f"parent {parent_id} root module absent from manifest")
        certified = selected.parent
        root_src = certified / module_path(root_module, ".lean")
        root_obj = manifest_olean_path(
            certified, root_entry.get("olean_path", module_path(root_module, ".olean").as_posix())
        )
        if not root_src.is_file() or not root_obj.is_file():
            raise SystemExit(f"parent {parent_id} root source/object missing")
        if sha256(root_src) != root_entry["source_sha256"]:
            raise SystemExit(f"parent {parent_id} root source hash mismatch")
        if sha256(root_obj) != root_entry["olean_sha256"]:
            raise SystemExit(f"parent {parent_id} root object hash mismatch")
        toolchain = (
            str(manifest.get("lean_version")),
            str(manifest.get("lean_binary", {}).get("sha256")),
        )
        toolchains.add(toolchain)
        process_manifest(selected, candidates, f"parent-{parent_id}", required=True)
        parent_manifests.append(selected)
        receipt_file = next(iter(root.rglob("selected-root-acceptance.json")), None)
        parent_records[parent_id] = {
            "run_id": run_ids.get(parent_id),
            "artifact_id": artifact_ids.get(parent_id),
            "artifact_root": str(root),
            "manifest": str(selected),
            "manifest_sha256": sha256(selected),
            "proof_source_revision": manifest["proof_source_revision"],
            "theorem": expected_theorem,
            "parent_table": table,
            "table_code": str(code),
            "weighted_bound": bound,
            "root_source_sha256": root_entry["source_sha256"],
            "root_olean_sha256": root_entry["olean_sha256"],
            "root_module_identity_sha256": root_entry.get("module_identity_sha256"),
            "selected_root_receipt_sha256": sha256(receipt_file) if receipt_file else None,
            "module_count": len(manifest["modules"]),
        }
        bounds[parent_id] = bound

    if len(toolchains) != 1:
        raise SystemExit(f"parent artifacts have incompatible Lean toolchains: {sorted(toolchains)}")
    allowed_toolchain = next(iter(toolchains))

    seen = set(parent_manifests)
    for root in map(Path, args.artifact_root):
        if root.exists():
            scan_artifact_root(root, candidates, seen, allowed_toolchain)

    out_dir = Path(args.out_dir)
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True)

    modules: list[dict[str, Any]] = []
    conflicts: list[dict[str, Any]] = []
    for module in sorted(candidates):
        data = candidates[module]
        source_hashes = {x["sha256"] for x in data["source"]}
        object_hashes = {x["sha256"] for x in data["olean"]}
        identities = {x["identity"] for x in data["source"] + data["olean"] if x.get("identity")}
        if len(source_hashes) > 1 or len(object_hashes) > 1 or len(identities) > 1:
            conflicts.append({
                "module": module,
                "source_hashes": sorted(source_hashes),
                "object_hashes": sorted(object_hashes),
                "module_identity_hashes": sorted(identities),
                "origins": sorted({x["origin"] for xs in data.values() for x in xs}),
            })
            if module in root_modules:
                raise SystemExit(f"selected parent root has conflicting artifacts: {module}")
            continue
        rel = module_path(module)
        record: dict[str, Any] = {
            "module": module,
            "origins": sorted({x["origin"] for xs in data.values() for x in xs}),
        }
        if data["source"]:
            src = Path(data["source"][0]["path"])
            dest = out_dir / rel.with_suffix(".lean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dest)
            record["source_sha256"] = next(iter(source_hashes))
            record["source_bytes"] = dest.stat().st_size
        if data["olean"]:
            obj = Path(data["olean"][0]["path"])
            dest = out_dir / rel.with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(obj, dest)
            record["olean_sha256"] = next(iter(object_hashes))
            record["olean_bytes"] = dest.stat().st_size
        record["module_identity_sha256"] = next(iter(identities)) if identities else None
        modules.append(record)

    for parent_id in expected_ids:
        root_module = f"Agent5Raw11Extra{parent_id}"
        if not any(x["module"] == root_module and "olean_sha256" in x and "source_sha256" in x for x in modules):
            raise SystemExit(f"selected parent root {root_module} was not exported")

    receipt = {
        "schema_version": 1,
        "parents": parent_records,
        "common_bound": max(4663, *bounds.values()),
        "lean_version": allowed_toolchain[0],
        "lean_binary_sha256": allowed_toolchain[1],
        "precompiled_module_count": len(modules),
        "quarantined_module_count": len(conflicts),
        "quarantined_modules": conflicts,
        "modules": modules,
    }
    (out_dir / "precompiled-index.json").write_text(json.dumps(receipt, indent=2) + "\n")
    receipt_path = Path(args.receipt)
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "common_bound": receipt["common_bound"],
        "precompiled_module_count": len(modules),
        "quarantined_module_count": len(conflicts),
        "parent_table_codes": {k: v["table_code"] for k, v in parent_records.items()},
        "parent_bounds": bounds,
        "lean_version": receipt["lean_version"],
    }, indent=2))


if __name__ == "__main__":
    main()
