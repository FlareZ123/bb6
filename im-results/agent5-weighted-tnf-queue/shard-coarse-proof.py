#!/usr/bin/env python3
"""Schedule the existing frozen q0 proof; never change its mathematical claims."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

IDENTITY = ("source_sha256", "project_imports", "olean_sha256",
            "import_closure_sha256", "module_identity_sha256", "olean_path")

def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def imports(path):
    return [m for line in path.read_text().splitlines()
            if (match := re.match(r"^import\s+(.+)$", line))
            for m in match.group(1).split()]

def partition(directory, count):
    manifest = json.loads((directory / "manifest.json").read_text())
    stem = "Agent5Q0Coarse" + str(manifest["id"])
    names = set(manifest["modules"])
    assert stem in names and count > 0
    core = {m for m in names if m == stem + "Base" or m.startswith(stem + "Long")}
    graph = {m: imports(directory / (m + ".lean")) for m in names}
    external = {d for ds in graph.values() for d in ds if d not in names}
    sub = names - core - {stem}
    # Schedule terminal submodules independently, even when the parent has
    # one very large direct subtree. The final join checks internal nodes.
    leaves = {m for m in sub if not set(graph[m]) & sub}
    groups = [[] for _ in range(count)]
    loads = [0] * count
    sizes = {m: (directory / (m + ".lean")).stat().st_size for m in sub}
    for m in sorted(leaves, key=lambda m: (-sizes[m], m)):
        i = min(range(count), key=lambda i: (loads[i], i))
        groups[i].append(m)
        loads[i] += sizes[m]
    assert set().union(*(set(g) for g in groups)) == leaves
    (directory / (stem + "Core.lean")).write_text(
        "".join("import " + m + "\n" for m in sorted(core | external)))
    for i, roots in enumerate(groups):
        (directory / ("shard-" + str(i) + ".txt")).write_text(
            "".join(m + "\n" for m in sorted(roots)))
    print(json.dumps({"parent": stem, "bound": manifest["bound"],
                      "remaining": manifest["remaining"],
                      "terminal_submodules": len(leaves),
                      "internal_submodules": len(sub - leaves),
                      "groups": [{"roots": g, "bytes": n}
                                 for g, n in zip(groups, loads)]}))

def read_manifest(folder):
    return json.loads((folder / "manifest.json").read_text())

def thin(core, shard):
    base = {e["module"]: e for e in read_manifest(core)["modules"]}
    for e in read_manifest(shard)["modules"]:
        b = base.get(e["module"])
        if b is None:
            continue
        assert all(e[k] == b[k] for k in IDENTITY), e["module"]
        obj = shard / e["olean_path"]
        assert sha(obj) == e["olean_sha256"]
        obj.unlink()

def preflight_merge(core, shards):
    """Check every small manifest before creating/copying the merged object tree."""
    folders = [core, *shards]
    base = read_manifest(core)

    def manifest_identity(data):
        return (
            data.get("schema_version"),
            data.get("lean_version"),
            (data.get("lean_binary") or {}).get("sha256"),
            data.get("proof_source_revision"),
        )

    expected_metadata = manifest_identity(base)
    metadata_mismatches = []
    if base.get("schema_version") != 1:
        metadata_mismatches.append({
            "folder": str(core),
            "expected_schema_version": 1,
            "actual_schema_version": base.get("schema_version"),
        })
    module_conflicts = []
    unsafe_paths = []
    merged = {}
    first_folder = {}
    suppliers = {}
    duplicate_count = 0

    for folder in folders:
        data = read_manifest(folder)
        actual_metadata = manifest_identity(data)
        if actual_metadata != expected_metadata:
            metadata_mismatches.append({
                "folder": str(folder),
                "expected": expected_metadata,
                "actual": actual_metadata,
            })
        for entry in data["modules"]:
            module = entry["module"]
            rel = Path(entry["olean_path"])
            if rel.is_absolute() or ".." in rel.parts:
                unsafe_paths.append({
                    "module": module,
                    "folder": str(folder),
                    "olean_path": str(rel),
                })
                continue
            if module in merged:
                duplicate_count += 1
                differences = {
                    key: {"first": merged[module].get(key), "other": entry.get(key)}
                    for key in IDENTITY
                    if merged[module].get(key) != entry.get(key)
                }
                if differences:
                    module_conflicts.append({
                        "module": module,
                        "first_folder": first_folder[module],
                        "other_folder": str(folder),
                        "differing_identity_fields": differences,
                    })
            else:
                merged[module] = entry
                first_folder[module] = str(folder)
            if (folder / rel).is_file():
                suppliers.setdefault(module, []).append(str(folder))

    missing_project_imports = []
    missing_object_suppliers = []
    for module, entry in merged.items():
        missing = sorted(set(entry.get("project_imports", [])) - set(merged))
        if missing:
            missing_project_imports.append({
                "module": module,
                "missing_imports": missing,
            })
        if not suppliers.get(module):
            missing_object_suppliers.append(module)

    report = {
        "ok": not any((
            metadata_mismatches,
            module_conflicts,
            unsafe_paths,
            missing_project_imports,
            missing_object_suppliers,
        )),
        "manifest_directories": [str(folder) for folder in folders],
        "module_count": len(merged),
        "duplicate_module_entries": duplicate_count,
        "module_names": sorted(merged),
        "metadata_mismatches": metadata_mismatches,
        "module_conflicts": module_conflicts,
        "unsafe_paths": unsafe_paths,
        "missing_project_imports": missing_project_imports,
        "missing_object_suppliers": missing_object_suppliers,
        "object_supplier_directory_count": len({
            folder for values in suppliers.values() for folder in values
        }),
    }
    return base, merged, report


def merge(core, shards, output):
    base, merged, report = preflight_merge(core, shards)
    report_path = output.parent / (output.name + "-preflight.json")
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    if not report["ok"]:
        raise SystemExit(
            "manifest preflight failed; no object files were copied; "
            f"see {report_path}"
        )

    # Only start materializing the union after every manifest, import edge,
    # module identity, and potential object supplier has passed preflight.
    output.mkdir(parents=True, exist_ok=False)
    for folder in [core, *shards]:
        data = read_manifest(folder)
        for entry in data["modules"]:
            module = entry["module"]
            rel = Path(entry["olean_path"])
            obj = folder / rel
            dst = output / rel
            if obj.is_file():
                actual = sha(obj)
                if actual != entry["olean_sha256"]:
                    raise SystemExit(
                        f"object hash mismatch for {module} in {folder}: "
                        f"{actual} != {entry['olean_sha256']}"
                    )
                if dst.exists():
                    existing = sha(dst)
                    if existing != entry["olean_sha256"]:
                        raise SystemExit(
                            f"merged object hash mismatch for {module}: "
                            f"{existing} != {entry['olean_sha256']}"
                        )
                else:
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(obj, dst)

    # Resolve suppliers globally: a thinned manifest may omit its object
    # because an earlier or later manifest supplies the same exact identity.
    for module, entry in merged.items():
        dst = output / entry["olean_path"]
        if not dst.is_file():
            raise SystemExit(f"no copied object supplier for {module}")
        actual = sha(dst)
        if actual != entry["olean_sha256"]:
            raise SystemExit(
                f"final object hash mismatch for {module}: "
                f"{actual} != {entry['olean_sha256']}"
            )

    base["modules"] = list(merged.values())
    base["module_count"] = len(merged)
    base["label"] = "q0 sharded precompiled union; not the final Cover"
    (output / "manifest.json").write_text(json.dumps(base, indent=2) + "\n")
    print("Merged", len(merged), "modules after manifest-first preflight")

def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest="mode", required=True)
    q = sub.add_parser("partition")
    q.add_argument("directory", type=Path)
    q.add_argument("count", type=int)
    q = sub.add_parser("thin")
    q.add_argument("core", type=Path)
    q.add_argument("shard", type=Path)
    q = sub.add_parser("merge")
    q.add_argument("core", type=Path)
    q.add_argument("output", type=Path)
    q.add_argument("shards", type=Path, nargs="*")
    a = p.parse_args()
    if a.mode == "partition":
        partition(a.directory, a.count)
    elif a.mode == "thin":
        thin(a.core, a.shard)
    else:
        merge(a.core, a.shards, a.output)

if __name__ == "__main__":
    main()
