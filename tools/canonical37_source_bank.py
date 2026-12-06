#!/usr/bin/env python3
"""Build a receipt-pinned source bank for the Canonical37 import graph.

This is a source-only preflight. It does not claim that the resulting source
bank is a compiled proof artifact or that BB(6) has been solved.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

from canonical37_recover_sources import SPECIAL_PROVIDERS, recover as recover_special

REPO_NAME = "FlareZ123/bb6"
REPO = Path(__file__).resolve().parents[1]
ROOT_MODULE = "im-results/agent29-raw47-after-raw112/Raw47Canonical37AfterRaw112.lean"

# Immutable Actions artifact IDs, their producer runs, and exact artifact names.
ARTIFACTS = {
    "subset": (47328981013, 15841445449, "canonical37-accepted-source-receipt-subset"),
    "diagnostics": (46661967556, 15498815675, "canonical37-resume-diagnostics"),
    "raw57": (46035478679, 15215304829, "raw57-rc2-sources"),
    "raw112": (45751911115, 15086130979, "raw112-generated-sources"),
    "raw122": (45655656030, 15043765926, "raw122-generated"),
    "raw124": (45908591612, 15159377345, "raw124-complete-parent-proof"),
    "raw124_frontier": (45883981997, 15148163947, "raw124-0lf-parent-frontier-source-audit"),
    "raw124_rc": (45887306671, 15150950633, "raw124-0lf-1rc-complete"),
    "raw124_0re": (45884922679, 15149067775, "raw124-0RE-source-accepted-repair-45884922679"),
    "raw108": (45788380944, 15101731441, "raw108-parent-proof"),
    "raw106": (45878084731, 15147725126, "agent10-raw106-canonical64-parent-source-accepted"),
    "raw79": (45878084731, 15148575654, "agent10-raw79-canonical64-parent-source-accepted"),
    "raw83": (45755362807, 15087730774, "raw83-parent-proof"),
    "raw85": (45585065939, 15008641615, "raw85-bound-certified"),
    "raw113": (45802897709, 15108067526, "raw113-parent-proof"),
    "raw95": (45919568346, 15164121806, "raw95-sharp-certified"),
    "raw99": (45926296755, 15166288975, "raw99-sharp-certified"),
    "raw103": (45919568346, 15163277898, "raw103-sharp-certified"),
    "raw105": (45919568346, 15164195888, "raw105-sharp-certified"),
    "raw61": (46032302566, 15214449431, "raw61-prefix-parent-certified"),
    "raw63": (45948590270, 15176425936, "raw63-prefix-parent-certified"),
    "raw67": (46034483043, 15215133983, "raw67-prefix-parent-certified"),
    "raw69": (45585422842, 15007309346, "raw69-bound-certified"),
    "raw73": (45584889944, 15008541852, "raw73-bound-certified"),
    "raw78": (45585432166, 15007424155, "raw78-bound-certified"),
    # Metadata-only: this accepted kernel-replay artifact backs the Raw59
    # generated-module descriptor. Its 4.3 GB payload is not downloaded here.
    "raw59_stage": (45897242410, 15159864837, "canonical64-raw59-staged-integrated"),
    # Metadata-only: final selected-parent source is regenerated from the
    # committed generator, rather than downloading the 5.7 GB object closure.
    "canonical_selected": (45880290680, 15147189928, "canonical64-selected-parent-integrated"),
}

PINNED_OUTER = {
    "subset": {
        "size": 59075241,
        "digest": "sha256:33c5f6a8037cc67ddb6bcbe589c492933e221d9f645eea6d35e8f70d69f8fa5f",
    },
    "raw124_frontier": {
        "size": 254377789,
        "digest": "sha256:43ff61e9d9e64e4bc8a71f2c8dd9f748a98c3b01be6d0c3dbadcc533b54aa343",
    },
    "diagnostics": {
        "size": 52566581,
        "digest": "sha256:9751a474446124b983f011db1e5e5b6d4d91c7cdb6070c98d68dddeacda6c7a9",
    },
}

PREFIX_PROVIDER = (
    ("Raw122", "raw122"),
    ("Raw124ZeroLF", "raw124_frontier"),
    ("Raw124", "raw124"),
    ("Raw108", "raw108"),
    ("Raw106", "raw106"),
    ("Raw79", "raw79"),
    ("A10Raw83", "raw83"),
    ("Raw85", "raw85"),
    ("Raw113", "raw113"),
    ("SharpRaw95", "raw95"),
    ("Raw99", "raw99"),
    ("Raw103", "raw103"),
    ("SharpRaw105", "raw105"),
    ("Raw61", "raw61"),
    ("Raw63", "raw63"),
    ("Raw67", "raw67"),
    ("Raw69", "raw69"),
    ("Raw73", "raw73"),
    ("Raw78", "raw78"),
)

EXACT_PROVIDER = {
    "Raw124B0REData": "raw124_0re",
    "Agent12RCFinal": "raw124_rc",
    "Agent7Raw124ZeroLF0RA": "raw124_frontier",
    "Agent7Raw124ZeroLF1RB": "raw124_frontier",
}

def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def sha_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()

def run(args: list[str], *, cwd: Path = REPO, capture: bool = False) -> subprocess.CompletedProcess:
    return subprocess.run(
        args, cwd=cwd, check=True, text=True,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.PIPE if capture else None,
    )

def artifact_metadata(key: str) -> dict:
    run_id, artifact_id, name = ARTIFACTS[key]
    raw = run(["gh", "api", f"repos/{REPO_NAME}/actions/artifacts/{artifact_id}"], capture=True)
    meta = json.loads(raw.stdout)
    assert int(meta["id"]) == artifact_id, (key, meta.get("id"))
    assert meta["name"] == name, (key, meta.get("name"), name)
    assert int(meta["workflow_run"]["id"]) == run_id, (key, meta["workflow_run"]["id"])
    assert not meta["expired"], f"pinned source artifact expired: {key}/{artifact_id}"
    pinned = PINNED_OUTER.get(key)
    if pinned:
        assert int(meta["size_in_bytes"]) == pinned["size"], (key, meta["size_in_bytes"])
        assert meta.get("digest") == pinned["digest"], (key, meta.get("digest"))
    return {
        "key": key, "run_id": run_id, "artifact_id": artifact_id,
        "name": name, "size_in_bytes": int(meta["size_in_bytes"]),
        "digest": meta.get("digest"), "expired": bool(meta["expired"]),
        "head_sha": meta.get("workflow_run", {}).get("head_sha"),
    }

def download_artifact(key: str, dest: Path) -> tuple[Path, dict]:
    meta = artifact_metadata(key)
    dest.mkdir(parents=True, exist_ok=True)
    run([
        "gh", "run", "download", str(meta["run_id"]),
        "--repo", REPO_NAME, "--name", meta["name"], "--dir", str(dest),
    ])
    return dest, meta

def find_one(root: Path, filename: str) -> Path:
    hits = list(root.rglob(filename))
    if len(hits) != 1:
        raise RuntimeError(f"expected exactly one {filename} under {root}, found {len(hits)}")
    return hits[0]

def copy_unique(source: Path, destination: Path, records: dict, provider: dict) -> None:
    name = source.stem
    digest = sha_file(source)
    target = destination / source.name
    if target.exists():
        existing = sha_file(target)
        if existing != digest:
            raise RuntimeError(f"source collision for {name}: {target} ({existing}) vs {source} ({digest})")
    else:
        shutil.copy2(source, target)
    records[name] = {
        "source_path": provider.get("artifact_member_path") or provider.get("subset_member_path") or source.name,
        "bank_path": target.name,
        "source_sha256": digest,
        **provider,
    }

def copy_exact_modules(key: str, modules: list[str], root: Path, generated: Path,
                       records: dict, metadata: dict) -> None:
    files = list(root.rglob("*.lean"))
    for module in modules:
        candidates = [p for p in files if p.stem == module]
        if not candidates:
            raise RuntimeError(f"{key} artifact {metadata['artifact_id']} lacks {module}.lean")
        hashes = {sha_file(p) for p in candidates}
        if len(hashes) != 1:
            raise RuntimeError(f"{key} artifact has conflicting copies of {module}: {candidates}")
        source = sorted(candidates)[0]
        copy_unique(source, generated, records, {
            "provider": key,
            "producer_run_id": metadata["run_id"],
            "artifact_id": metadata["artifact_id"],
            "artifact_name": metadata["name"],
            "artifact_digest": metadata["digest"],
            "artifact_member_path": str(source.relative_to(root)),
        })

def copy_raw124_frontier_modules(modules: list[str], root: Path, generated: Path,
                                 records: dict, meta: dict, checkpoint: dict) -> None:
    manifest_path = find_one(root, "frontier.manifest.json")
    manifest = json.loads(manifest_path.read_text())
    claim = manifest.get("claim") or {}
    if (claim.get("theorem") != "BB6.Agent2Raw124ZeroLFParentFrontier.parent_cut"
            or claim.get("parent_table") != "1RB---_1RC---_0RD---_1LD1RE_---1LF_0LF"
            or manifest["proof_source_revision"] != meta["head_sha"]):
        raise RuntimeError("Raw124 0LF frontier receipt mismatch")
    pins = module_object_pins(checkpoint)
    entries = {item["module"]: item for item in manifest["modules"]}
    sources = list(root.rglob("*.lean"))
    for module in modules:
        entry = entries[module]
        if entry["olean_sha256"] != pins[module]["olean_sha256"]:
            raise RuntimeError(f"Raw124 0LF checkpoint object mismatch: {module}")
        candidates = [p for p in sources if p.stem == module and sha_file(p) == entry["source_sha256"]]
        if not candidates:
            raise RuntimeError(f"Raw124 0LF source hash unmatched: {module}")
        source = sorted(candidates)[0]
        copy_unique(source, generated, records, {
            "provider": "raw124_frontier",
            "producer_run_id": meta["run_id"],
            "artifact_id": meta["artifact_id"],
            "artifact_name": meta["name"],
            "artifact_digest": meta["digest"],
            "artifact_member_path": str(source.relative_to(root)),
            "branch_manifest_sha256": sha_file(manifest_path),
            "branch_olean_sha256": entry["olean_sha256"],
        })
        print(f"Recovered {module} from exact Raw124 0LF frontier ({meta['artifact_id']})", flush=True)


def copy_prefix_modules(key: str, prefix: str, root: Path, generated: Path,
                        records: dict, metadata: dict, exclude: set[str] | None = None) -> None:
    exclude = exclude or set()
    files = [p for p in root.rglob("*.lean") if p.stem.startswith(prefix) and p.stem not in exclude]
    if not files:
        raise RuntimeError(f"{key} artifact contains no {prefix} Lean sources")
    for source in sorted(files):
        copy_unique(source, generated, records, {
            "provider": key,
            "producer_run_id": metadata["run_id"],
            "artifact_id": metadata["artifact_id"],
            "artifact_name": metadata["name"],
            "artifact_digest": metadata["digest"],
            "artifact_member_path": str(source.relative_to(root)),
        })

def flatten_subset_sources(work: Path, generated: Path, records: dict) -> None:
    for source in sorted(work.rglob("*.lean")):
        # Raw57 and Raw112 sources are restored from their exact producer archives below.
        if source.stem.startswith(("Raw57", "Raw112")):
            continue
        copy_unique(source, generated, records, {
            "provider": "preserved-source-receipt-subset",
            "producer_run_id": 47328981013,
            "artifact_id": 15841445449,
            "artifact_name": ARTIFACTS["subset"][2],
            "subset_member_path": str(source.relative_to(work)),
        })

def verify_and_extract_subset(subset_dir: Path, work: Path) -> tuple[dict, dict]:
    outer = find_one(subset_dir, "source-receipt-subset.zip")
    inv_path = find_one(subset_dir, "subset-inventory.json")
    checkpoint_path = find_one(subset_dir, "checkpoint.json")
    preservation_path = find_one(subset_dir, "preservation.json")
    inventory = json.loads(inv_path.read_text())
    checkpoint = json.loads(checkpoint_path.read_text())
    preservation = json.loads(preservation_path.read_text())
    with zipfile.ZipFile(outer) as archive:
        archive.extractall(work)
    return {
        "checkpoint_run_id": checkpoint.get("run_id"),
        "proof_source_revision": checkpoint.get("proof_source_revision"),
        "checkpoint_file_count": len(checkpoint["files"]),
        "subset_file_count": len(inventory.get("files", [])),
        "preservation": preservation,
        "subset_inventory_sha256": sha_file(inv_path),
        "nested_archive_sha256": sha_file(outer),
    }, checkpoint

def module_object_pins(checkpoint: dict) -> dict:
    by_module: dict[str, list[dict]] = {}
    for item in checkpoint["files"]:
        path = Path(item["path"])
        if path.name.endswith(".olean"):
            by_module.setdefault(path.stem, []).append(item)
    result = {}
    for module, entries in by_module.items():
        hashes = {entry["sha256"] for entry in entries}
        if len(hashes) == 1:
            result[module] = {
                "olean_sha256": next(iter(hashes)),
                "olean_paths": [entry["path"] for entry in entries],
            }
    return result

def provider_for(module: str) -> str:
    if module in EXACT_PROVIDER:
        return EXACT_PROVIDER[module]
    if module in ("Raw59KernelSlice", "CanonicalSelectedParentIntegrated"):
        return "generated"
    for prefix, provider in PREFIX_PROVIDER:
        if module.startswith(prefix):
            return provider
    raise RuntimeError(f"no pinned producer source artifact for missing module {module}")

def recover_raw124_branch_sources(modules: list[str], tmp: Path, generated: Path,
                                  records: dict, artifacts: dict, checkpoint: dict) -> None:
    """Recover missing Raw124 sources from the original accepted branch audits.

    The aggregate parent archive contains the composed object bank, not every
    generated source. Use the already-pinned branch catalogue, authenticate
    each ZIP, and require the source manifest's object hash to match the
    accepted checkpoint before selecting a source. No candidate is accepted
    merely because its module name matches.
    """
    import ast

    catalogue = REPO / "im-results/agent2-tnf-raw124/assemble_raw124_parent_partial.py"
    tree = ast.parse(catalogue.read_text())
    assignments = [node for node in tree.body if isinstance(node, ast.Assign)
                   and any(isinstance(t, ast.Name) and t.id == "ARTIFACTS" for t in node.targets)]
    if len(assignments) != 1 or not isinstance(assignments[0].value, ast.List):
        raise RuntimeError("Raw124 branch catalogue has unexpected structure")
    specs = []
    for node in assignments[0].value.elts:
        if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Name) or node.func.id != "dict" or node.args:
            raise RuntimeError("Raw124 branch catalogue entry is not a literal dict")
        specs.append({kw.arg: ast.literal_eval(kw.value) for kw in node.keywords})
    if len(specs) != 21 or len({spec["aid"] for spec in specs}) != len(specs):
        raise RuntimeError("Raw124 branch catalogue size or uniqueness changed")

    pins = module_object_pins(checkpoint)
    pending = set(modules)
    rejected = {module: [] for module in modules}
    tmp.mkdir(parents=True, exist_ok=True)
    for spec in specs:
        if not pending:
            break
        key = "raw124_branch_" + spec["label"]
        ARTIFACTS[key] = (spec["run"], spec["aid"], spec["name"])
        PINNED_OUTER[key] = {"size": spec["size"], "digest": "sha256:" + spec["sha"]}
        meta = artifact_metadata(key)
        archive_path = tmp / f"{spec['aid']}.zip"
        with archive_path.open("wb") as stream:
            subprocess.run(["gh", "api", f"repos/{REPO_NAME}/actions/artifacts/{spec['aid']}/zip"],
                           cwd=REPO, stdout=stream, check=True)
        if sha_file(archive_path) != spec["sha"]:
            raise RuntimeError(f"Raw124 branch archive digest mismatch: {spec['aid']}")
        artifacts[key] = meta
        try:
            with zipfile.ZipFile(archive_path) as archive:
                names = archive.namelist()
                manifests = []
                for name in names:
                    if Path(name).name != "manifest.json":
                        continue
                    data = json.loads(archive.read(name))
                    claim = data.get("claim") or {}
                    if claim.get("theorem") == spec["theorem"] and claim.get("weighted_bound") == spec["bound"]:
                        manifests.append((name, data))
                if len(manifests) != 1:
                    raise RuntimeError(f"Raw124 branch manifest not unique: {spec['aid']}")
                manifest_name, manifest = manifests[0]
                if "4.36.0-rc2" not in str(manifest.get("lean_version", "")):
                    raise RuntimeError(f"Raw124 branch compiler version mismatch: {spec['aid']}")
                if manifest.get("proof_source_revision") != meta["head_sha"]:
                    raise RuntimeError(f"Raw124 branch revision mismatch: {spec['aid']}")
                entries = {entry["module"]: entry for entry in manifest["modules"]}
                if spec["root"] not in entries:
                    raise RuntimeError(f"Raw124 branch root absent: {spec['aid']}")
                for module in sorted(pending & entries.keys()):
                    entry = entries[module]
                    pin = pins.get(module)
                    if pin is None or entry.get("olean_sha256") != pin["olean_sha256"]:
                        rejected[module].append((spec["aid"], entry.get("olean_sha256")))
                        continue
                    candidates = [name for name in names if Path(name).name == module + ".lean"
                                  and sha_bytes(archive.read(name)) == entry["source_sha256"]]
                    if not candidates:
                        rejected[module].append((spec["aid"], "source missing or hash mismatch"))
                        continue
                    member = sorted(candidates)[0]
                    target = generated / (module + ".lean")
                    payload = archive.read(member)
                    if target.exists() and sha_file(target) != entry["source_sha256"]:
                        raise RuntimeError(f"Raw124 recovered source collision: {module}")
                    target.write_bytes(payload)
                    records[module] = {
                        "provider": key,
                        "producer_run_id": spec["run"],
                        "artifact_id": spec["aid"],
                        "artifact_name": spec["name"],
                        "artifact_digest": meta["digest"],
                        "artifact_member_path": member,
                        "source_path": member,
                        "bank_path": target.name,
                        "source_sha256": entry["source_sha256"],
                        "branch_manifest_path": manifest_name,
                        "branch_manifest_sha256": sha_bytes(archive.read(manifest_name)),
                        "branch_olean_sha256": entry["olean_sha256"],
                    }
                    pending.remove(module)
                    print(f"Recovered {module} from exact Raw124 branch {spec['label']} ({spec['aid']})", flush=True)
        finally:
            archive_path.unlink(missing_ok=True)
    if pending:
        details = {module: rejected[module] for module in sorted(pending)}
        raise RuntimeError(f"Raw124 source recovery incomplete; unmatched checkpoint objects: {details}")



# Resume the known, byte-pinned partial bank instead of downloading 26,995
# previously recovered source files again. This transport is not an accepted
# proof closure: its prior graph audit never completed.
PARTIAL_PIN = {
    "run_id": 47636824426, "artifact_id": 15982064134,
    "name": "canonical37-source-closure-preflight",
    "head_sha": "026390b995a74ce303e8a02ef4dbf9c018403eaa",
    "size_in_bytes": 42030513,
    "digest": "sha256:8c3db8a06d7d73b9a501d6e1194ac33fea3ec03818bba6b5171c58f7c6d3c12d",
}
PARTIAL_MISSING = {
    "Raw124B0REData", "Agent12RCFinal", "Raw69Data", "Raw73Data", "Raw78Data",
}


def restore_partial_bank(archive_path: Path, generated: Path, records: dict,
                         artifacts: dict, missing_modules: list[str], checkpoint: dict) -> dict:
    """Import authenticated partial-bank source bytes, checking recorded hashes.

    The exact archive is a previous output of this same recovery lane. The
    current invocation still runs the complete graph/overlay audit and must
    not use this as a theorem-bearing or complete source artifact.
    """
    from pathlib import PurePosixPath

    with zipfile.ZipFile(archive_path) as archive:
        members = [entry for entry in archive.infolist() if not entry.is_dir()]
        report_hits = [entry for entry in members
                       if PurePosixPath(entry.filename).name == "source-bank-recovery.json"]
        if len(report_hits) != 1:
            raise RuntimeError("partial bank recovery record is not unique")
        report_bytes = archive.read(report_hits[0])
        report = json.loads(report_bytes)
        if set(report["failures"]) != SPECIAL_PROVIDERS:
            raise RuntimeError("partial bank failure set does not match the five-provider handoff")
        recovered = report["recovered"]
        expected = {m for m in missing_modules if provider_for(m) != "generated"} - PARTIAL_MISSING
        if not expected <= set(recovered):
            raise RuntimeError(f"partial bank lacks recovery records: {sorted(expected - set(recovered))}")
        if PARTIAL_MISSING & set(recovered):
            raise RuntimeError("partial bank unexpectedly claims the five failed source modules")
        pins = module_object_pins(checkpoint)
        for entry in members:
            parts = PurePosixPath(entry.filename).parts
            if len(parts) != 2 or parts[0] != "generated" or not parts[1].endswith(".lean"):
                continue
            name = parts[1]
            module = Path(name).stem
            if module in records:
                raise RuntimeError(f"duplicate partial-bank module: {module}")
            payload = archive.read(entry)
            digest = sha_bytes(payload)
            old = recovered.get(module)
            if old:
                if old["source_sha256"] != digest or old["bank_path"] != name:
                    raise RuntimeError(f"partial bank source record mismatch: {module}")
                prior_object = old.get("branch_olean_sha256") or old.get("accepted_olean_sha256")
                if prior_object and pins.get(module, {}).get("olean_sha256") != prior_object:
                    raise RuntimeError(f"partial bank checkpoint object mismatch: {module}")
            target = generated / name
            if target.exists() and sha_file(target) != digest:
                raise RuntimeError(f"partial bank source collision: {module}")
            target.write_bytes(payload)
            records[module] = {
                "provider": "pinned-partial-source-bank",
                "source_path": entry.filename,
                "bank_path": name,
                "source_sha256": digest,
                **(old or {}),
                "partial_transport_artifact_id": PARTIAL_PIN["artifact_id"],
                "partial_transport_digest": PARTIAL_PIN["digest"],
            }
        if not expected <= records.keys():
            raise RuntimeError(f"partial bank source bytes missing: {sorted(expected - records.keys())}")
        if PARTIAL_MISSING & records.keys():
            raise RuntimeError("partial bank unexpectedly contains one of the five failed modules")
        # The Actions upload count includes metadata files. The byte-pinned
        # ZIP and the exact recovery roster authenticate its source inventory.
        if not records:
            raise RuntimeError("empty partial-bank source inventory")
        artifacts.update(report["artifacts"])
        return {
            **PARTIAL_PIN, "source_file_count": len(records),
            "recovered_record_count": len(recovered),
            "recovery_report_sha256": sha_bytes(report_bytes),
            "previous_failures": report["failures"],
        }


def download_partial_bank(tmp: Path, generated: Path, records: dict, artifacts: dict,
                          missing_modules: list[str], checkpoint: dict) -> dict:
    pin = PARTIAL_PIN
    artifact = json.loads(run(["gh", "api",
        f"repos/{REPO_NAME}/actions/artifacts/{pin['artifact_id']}"], capture=True).stdout)
    producer = json.loads(run(["gh", "api",
        f"repos/{REPO_NAME}/actions/runs/{pin['run_id']}"], capture=True).stdout)
    if (artifact["id"] != pin["artifact_id"] or artifact["expired"]
            or artifact["name"] != pin["name"]
            or artifact["size_in_bytes"] != pin["size_in_bytes"]
            or artifact["digest"] != pin["digest"]
            or artifact["workflow_run"]["id"] != pin["run_id"]
            or artifact["workflow_run"]["head_sha"] != pin["head_sha"]
            or producer["head_sha"] != pin["head_sha"]
            or producer["conclusion"] != "failure"
            or producer["path"] != ".github/workflows/agent40-canonical37-source-closure.yml"):
        raise RuntimeError("partial bank transport identity mismatch")
    tmp.mkdir(parents=True, exist_ok=True)
    path = tmp / "partial-source-bank.zip"
    with path.open("wb") as stream:
        subprocess.run(["gh", "api", f"repos/{REPO_NAME}/actions/artifacts/{pin['artifact_id']}/zip"],
                       cwd=REPO, stdout=stream, check=True)
    if path.stat().st_size != pin["size_in_bytes"] or "sha256:" + sha_file(path) != pin["digest"]:
        raise RuntimeError("partial bank ZIP bytes mismatch")
    try:
        summary = restore_partial_bank(path, generated, records, artifacts, missing_modules, checkpoint)
        artifacts["partial_source_bank"] = pin
        return summary
    finally:
        path.unlink(missing_ok=True)


def generate_canonical_sources(work: Path, generated: Path) -> dict:
    export_dir = REPO / "im-results/agent10-raw42-after-raw47"
    sys.path.insert(0, str(export_dir))
    import export_canonical37

    evidence = work / "evidence"
    raw39_parent = json.loads((evidence / "raw39-parent-accepted.json").read_text())
    raw39_manifest = json.loads((evidence / "raw39-la-source-manifest.json").read_text())
    producer = raw39_parent["producers"]["0LA"]
    export_canonical37.run_raw39la_generator(
        work, generated, str(producer["source_revision"])
    )
    raw39_entries = [
        item for item in raw39_manifest.get("modules", [])
        if item.get("module") == "Raw39LAComplete"
    ]
    if len(raw39_entries) != 1:
        raise RuntimeError("Raw39LAComplete source manifest is not unique")
    raw39_source = generated / "Raw39LAComplete.lean"
    if sha_file(raw39_source) != raw39_entries[0]["source_sha256"]:
        raise RuntimeError("regenerated Raw39LAComplete does not match accepted source pin")

    # This committed generator deterministically reconstructs the accepted
    # Canonical46 ready source and the Canonical41 five-parent graft.
    canonical41 = export_canonical37.reconstruct_canonical41_extra(generated)

    selected_dir = REPO / "im-results/agent31-shared-core"
    sys.path.insert(0, str(selected_dir))
    import assemble_canonical_selected
    accepted = [{"label": f"raw{raw}"} for raw in ("119", "115", "58", "108", "118", "113")]
    body, selected_names = assemble_canonical_selected.final_source(accepted)
    selected_source = generated / "CanonicalSelectedParentIntegrated.lean"
    selected_source.write_text(body + ("" if body.endswith("\n") else "\n"))
    if not selected_names or not body.strip():
        raise RuntimeError("selected-parent source generator returned an incomplete source")

    # Raw59KernelSlice is produced by the accepted KernelStage relocation
    # pipeline, not by an ordinary Lean source module. This descriptor records
    # its source lineage for graph traversal; the object itself remains pinned
    # to the canonical64-raw59-kernel-staged artifact and checkpoint object hash.
    raw59_descriptor = generated / "Raw59KernelSlice.lean"
    raw59_descriptor.write_text(
        "-- Source-graph descriptor for the kernel-replayed Raw59KernelSlice object.\n"
        "-- Its theorem-bearing object is pinned to artifact 15159864837.\n"
        "-- The relocation roots are BB6.Agent32Raw59Exact.cover and BB6.Agent32Raw59.p59.\n"
        "import Raw59Exact\n"
        "import Raw59ParentCover\n"
    )
    return {
        "raw39_source_sha256": sha_file(raw39_source),
        "canonical41_extra_source": str(canonical41),
        "canonical41_extra_sha256": sha_file(canonical41),
        "canonical46_ready_source_sha256": sha_file(generated / "Canonical46Ready106R79R83R85R69R73R78.lean"),
        "canonical_selected_source_sha256": sha_file(selected_source),
        "canonical_selected_generator": "im-results/agent31-shared-core/assemble_canonical_selected.py",
        "canonical_selected_parent_labels": [item["label"] for item in accepted],
        "raw59_descriptor_sha256": sha_file(raw59_descriptor),
        "raw59_descriptor_kind": "kernel-replay-import-lineage-descriptor",
    }

def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("/tmp/canonical37-source-closure"))
    parser.add_argument("--resume-partial", action="store_true",
                        help="reuse exact prior partial source bank; recover only failed providers")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    tmp = output / "tmp"
    work = output / "work"
    generated = output / "generated"
    generated.mkdir(parents=True, exist_ok=True)
    source_records: dict[str, dict] = {}
    artifact_records = {}

    subset_dir, subset_meta = download_artifact("subset", tmp / "subset")
    diagnostics_dir, diagnostics_meta = download_artifact("diagnostics", tmp / "diagnostics")
    artifact_records["subset"] = subset_meta
    artifact_records["diagnostics"] = diagnostics_meta
    subset_summary, checkpoint = verify_and_extract_subset(subset_dir, work)
    inventory_path = find_one(diagnostics_dir, "canonical37-source-inventory.json")
    original_inventory = json.loads(inventory_path.read_text())
    missing_modules = sorted({item["module"] for item in original_inventory.get("missing", [])})
    ambiguous_modules = original_inventory.get("ambiguous", [])

    partial_summary = None
    if args.resume_partial:
        partial_summary = download_partial_bank(tmp, generated, source_records,
            artifact_records, missing_modules, checkpoint)
    else:
        flatten_subset_sources(work, generated, source_records)

        # Raw57 and Raw112 are support archives rather than missing-module families.
        for key, prefix, excluded in (
            ("raw57", "Raw57", {"Raw57ParentCover"}),
            ("raw112", "Raw112", set()),
        ):
            root, meta = download_artifact(key, tmp / key)
            artifact_records[key] = meta
            copy_prefix_modules(key, prefix, root, generated, source_records, meta, excluded)
            shutil.rmtree(root, ignore_errors=True)

    groups: dict[str, list[str]] = {}
    generated_modules = []
    for module in missing_modules:
        provider = provider_for(module)
        if provider == "generated":
            generated_modules.append(module)
        elif not args.resume_partial or module not in source_records:
            groups.setdefault(provider, []).append(module)

    failures = {}
    for key, modules in sorted(groups.items()):
        root = tmp / key
        try:
            if key in SPECIAL_PROVIDERS:
                recover_special(key, modules, root, generated, source_records,
                                artifact_records, module_object_pins(checkpoint))
            else:
                root, meta = download_artifact(key, root)
                artifact_records[key] = meta
                if key == "raw124":
                    # Parent archive has no generated sources for some branch modules.
                    present = {p.stem for p in root.rglob("*.lean")}
                    available = [module for module in modules if module in present]
                    absent = [module for module in modules if module not in present]
                    copy_exact_modules(key, available, root, generated, source_records, meta)
                    shutil.rmtree(root, ignore_errors=True)
                    if absent:
                        recover_raw124_branch_sources(absent, tmp / "raw124-branch-zips",
                                                      generated, source_records, artifact_records, checkpoint)
                elif key == "raw124_frontier":
                    copy_raw124_frontier_modules(modules, root, generated, source_records, meta, checkpoint)
                else:
                    # A missing module must not conceal the rest of the group's
                    # inventory or suppress independent producer groups.
                    missing = []
                    for module in modules:
                        try:
                            copy_exact_modules(key, [module], root, generated, source_records, meta)
                        except RuntimeError as exc:
                            missing.append(str(exc))
                    if missing:
                        raise RuntimeError("; ".join(missing))
        except (RuntimeError, ValueError, AssertionError, KeyError, OSError, subprocess.CalledProcessError) as exc:
            failures[key] = str(exc)
            print(f"Source provider {key} failed: {exc}", file=sys.stderr, flush=True)
        finally:
            shutil.rmtree(root, ignore_errors=True)
        (output / "source-bank-recovery.json").write_text(json.dumps({
            "artifacts": artifact_records,
            "recovered": {module: source_records[module] for module in missing_modules if module in source_records},
            "failures": failures,
        }, indent=2) + "\n")
    if failures:
        raise RuntimeError(f"Source provider failures (all groups attempted): {failures}")

    # Verify the two large generated-module producer artifacts without
    # downloading their multi-gigabyte object closures.
    artifact_records["raw59_stage"] = artifact_metadata("raw59_stage")
    artifact_records["canonical_selected"] = artifact_metadata("canonical_selected")

    generated_metadata = generate_canonical_sources(work, generated)
    raw112_receipt = json.loads((work / "evidence" / "raw112-after-raw39-canonical38.json").read_text())
    raw57_pin = raw112_receipt["accepted_predecessor"]["canonical40_source_pin"]
    raw57_source = REPO / raw57_pin["raw57_parent_source_path"]
    expected_raw57_sha = raw57_pin["raw57_parent_source_sha256"]
    if sha_file(raw57_source) != expected_raw57_sha:
        raise RuntimeError("tracked Raw57ParentCover source does not match accepted predecessor receipt")
    bridge_source = generated / "Raw39Canonical40Bridge.lean"
    if not bridge_source.is_file():
        raise RuntimeError("Raw39Canonical40Bridge source is absent from the preserved source subset")

    object_pins = module_object_pins(checkpoint)
    module_map = {}
    for module in missing_modules:
        if module == "Raw59KernelSlice":
            provider = {
                "provider": "raw59_stage",
                "producer_run_id": artifact_records["raw59_stage"]["run_id"],
                "artifact_id": artifact_records["raw59_stage"]["artifact_id"],
                "artifact_name": artifact_records["raw59_stage"]["name"],
                "artifact_digest": artifact_records["raw59_stage"]["digest"],
                "kind": "kernel-replay-import-lineage-descriptor",
                "source_path": "generated/Raw59KernelSlice.lean",
                "source_sha256": sha_file(generated / "Raw59KernelSlice.lean"),
            }
        elif module == "CanonicalSelectedParentIntegrated":
            provider = {
                "provider": "canonical_selected",
                "producer_run_id": artifact_records["canonical_selected"]["run_id"],
                "artifact_id": artifact_records["canonical_selected"]["artifact_id"],
                "artifact_name": artifact_records["canonical_selected"]["name"],
                "artifact_digest": artifact_records["canonical_selected"]["digest"],
                "kind": "regenerated-from-pinned-accepted-parent-list",
                "source_path": "generated/CanonicalSelectedParentIntegrated.lean",
                "source_sha256": sha_file(generated / "CanonicalSelectedParentIntegrated.lean"),
            }
        else:
            provider = source_records.get(module)
            if provider is None:
                raise RuntimeError(f"source bank did not record module {module}")
            provider = dict(provider)
            provider["kind"] = "accepted-producer-lean-source"
        pin = object_pins.get(module)
        if pin is None:
            raise RuntimeError(f"checkpoint has no unique object hash for {module}")
        module_map[module] = {**provider, **pin}

    module_map["Raw57ParentCover"] = {
        "kind": "receipt-selected-tracked-source",
        "source_path": str(raw57_source.relative_to(REPO)),
        "source_sha256": sha_file(raw57_source),
        "accepted_predecessor_source_sha256": expected_raw57_sha,
        **object_pins.get("Raw57ParentCover", {}),
    }
    module_map["Raw39LAComplete"] = {
        "kind": "regenerated-from-pinned-0LA-source-revision",
        "source_path": "generated/Raw39LAComplete.lean",
        "source_sha256": generated_metadata["raw39_source_sha256"],
        **object_pins.get("Raw39LAComplete", {}),
    }
    module_map["Canonical41Extra63R61R67R59R122"] = {
        "kind": "regenerated-from-accepted-parent-generators",
        "source_path": "generated/Canonical41Extra63R61R67R59R122.lean",
        "source_sha256": generated_metadata["canonical41_extra_sha256"],
        **object_pins.get("Canonical41Extra63R61R67R59R122", {}),
    }
    module_map["Canonical46Ready106R79R83R85R69R73R78"] = {
        "kind": "regenerated-from-accepted-parent-generators",
        "source_path": "generated/Canonical46Ready106R79R83R85R69R73R78.lean",
        "source_sha256": generated_metadata["canonical46_ready_source_sha256"],
        **object_pins.get("Canonical46Ready106R79R83R85R69R73R78", {}),
    }
    module_map["Raw39Canonical40Bridge"] = {
        "kind": "preserved-source-receipt-subset",
        "source_path": "generated/Raw39Canonical40Bridge.lean",
        "source_sha256": sha_file(bridge_source),
        **object_pins.get("Raw39Canonical40Bridge", {}),
    }
    module_map["CanonicalSelectedParentIntegrated"] = {
        **module_map.get("CanonicalSelectedParentIntegrated", {}),
        "kind": "regenerated-from-pinned-accepted-parent-list",
        "source_path": "generated/CanonicalSelectedParentIntegrated.lean",
        "source_sha256": generated_metadata["canonical_selected_source_sha256"],
    }
    module_map["Raw59KernelSlice"] = {
        **module_map.get("Raw59KernelSlice", {}),
        "kind": "kernel-replay-import-lineage-descriptor",
        "source_path": "generated/Raw59KernelSlice.lean",
        "source_sha256": generated_metadata["raw59_descriptor_sha256"],
        "replay_generator": "im-results/agent32-raw59/kernel-slice/stage_relocate.py",
        "replay_tool": "im-results/agent32-raw59/kernel-slice/KernelStage.lean",
    }

    out_inventory = output / "canonical37-source-inventory.json"
    audit_cmd = [
        sys.executable, "tools/audit_lean_source_graph.py",
        "--root", ROOT_MODULE,
        "--source-root", str(generated),
        "--override", f"Raw39Canonical40Bridge={generated / 'Raw39Canonical40Bridge.lean'}",
        "--override", f"FastBiDFA={REPO / 'im-results/agent32-raw59/FastBiDFA.lean'}",
        "--override", f"Raw57ParentCover={raw57_source}",
        "--override", f"Raw59KernelSlice={generated / 'Raw59KernelSlice.lean'}",
        "--selected-producer-report", str(work / "evidence" / "raw47-kernel-replay-report.json"),
        "--output", str(out_inventory),
    ]
    audit_log = subprocess.run(audit_cmd, cwd=REPO, text=True, capture_output=True, check=False)
    (output / "canonical37-source-inventory.log").write_text(audit_log.stdout + audit_log.stderr)
    if not out_inventory.is_file():
        raise RuntimeError("source graph audit did not write its inventory")
    final_inventory = json.loads(out_inventory.read_text())

    # Apply precisely the same source-root and module overrides to the manifest
    # traversal. --allow-missing-objects makes this a source-only manifest pass.
    manifest_path = output / "canonical37-source-only-manifest.json"
    overlay_cmd = [
        sys.executable, "im-results/agent25-raw43/overlay_manifest.py",
        str(work / "evidence" / "raw47-kernel-replay-report.json"), str(generated),
        "--source-root", str(generated),
        "--override", f"Raw39Canonical40Bridge={generated / 'Raw39Canonical40Bridge.lean'}",
        "--override", f"FastBiDFA={REPO / 'im-results/agent32-raw59/FastBiDFA.lean'}",
        "--override", f"Raw57ParentCover={raw57_source}",
        "--override", f"Raw59KernelSlice={generated / 'Raw59KernelSlice.lean'}",
        "--workdir", str(output / "manifest-work"),
        "--manifest-only", "--allow-missing-objects",
        "--artifact-dir", str(work / "canonical"),
        "--manifest", str(manifest_path),
        "--label", "Accepted Raw39+Raw112+Raw47 Canonical37 source-only preflight",
        "--theorem", "BB6.Agent29Raw47AfterRaw112.exact_at_champion_score",
        "--parent-table", "1RB---_1RC---_0RD---_1LD0RC_------_------",
        "--weighted-bound", "6766859",
        "--artifact-name", "canonical37-source-only-preflight",
        "--provenance-input", str(work / "evidence" / "raw112-after-raw39-canonical38.json"),
        "--provenance-input", str(work / "evidence" / "raw47-conditional-after-raw112-canonical37.json"),
        "--provenance-input", str(work / "evidence" / "raw47-after-raw112-canonical37.json"),
        "--provenance-input", str(work / "evidence" / "raw39-replay-report.json"),
        "--provenance-input", str(work / "evidence" / "raw47-kernel-replay-report.json"),
        "--provenance-input", str(work / "evidence" / "replay-stage-index.json"),
        "--provenance-input", str(work / "evidence" / "raw39-parent-accepted.json"),
        "--provenance-input", str(work / "evidence" / "raw39-la-source-manifest.json"),
        "--provenance-input", str(work / "evidence" / "raw39-object-merge.json"),
        "--provenance-input", str(work / "evidence" / "canonical40-raw57-delta.json"),
    ]
    overlay = subprocess.run(
        overlay_cmd, cwd=REPO, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    (output / "canonical37-source-only-manifest.log").write_text(overlay.stdout)
    manifest = {
        "schema": "bb6.canonical37.source-bank.v1",
        "scope": "source-only preflight; not a compiled proof artifact",
        "source_subset": subset_summary,
        "prior_partial_source_bank": partial_summary,
        "original_diagnostic": {
            "resolved_module_count": original_inventory.get("resolved_module_count"),
            "import_edge_count": original_inventory.get("import_edge_count"),
            "missing_module_count": len(missing_modules),
            "ambiguous_count": len(ambiguous_modules),
            "missing_modules": missing_modules,
            "ambiguous": ambiguous_modules,
        },
        "artifacts": artifact_records,
        "generated_sources": generated_metadata,
        "audit_returncode": audit_log.returncode,
        "manifest_traversal_returncode": overlay.returncode,
        "modules": module_map,
        "final_source_graph": {
            "resolved_module_count": final_inventory.get("resolved_module_count"),
            "import_edge_count": final_inventory.get("import_edge_count"),
            "missing": final_inventory.get("missing", []),
            "ambiguous": final_inventory.get("ambiguous", []),
            "cycles": final_inventory.get("cycles", []),
        },
        "raw57_source_selection": {
            "path": str(raw57_source),
            "source_sha256": sha_file(raw57_source),
            "accepted_predecessor_source_sha256": expected_raw57_sha,
        },
    }
    (output / "source-bank-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    summary = [
        "# Canonical37 source-only closure preflight",
        "",
        "This artifact is a source/dependency-graph preflight, not a compiled proof artifact and not a BB(6) solution.",
        "",
        f"- Original distinct missing modules: {len(missing_modules)}",
        f"- Original ambiguous modules: {len(ambiguous_modules)}",
        f"- Final resolved modules: {final_inventory.get('resolved_module_count')}",
        f"- Final import edges: {final_inventory.get('import_edge_count')}",
        f"- Final missing imports: {len(final_inventory.get('missing', []))}",
        f"- Final ambiguous modules: {len(final_inventory.get('ambiguous', []))}",
        f"- Final cycles: {len(final_inventory.get('cycles', []))}",
        f"- Source audit exit code: {audit_log.returncode}",
        f"- Manifest traversal exit code: {overlay.returncode}",
        "",
        "Raw57ParentCover is selected by the accepted predecessor receipt, not search-path precedence.",
        "Raw59KernelSlice is represented by a clearly labelled graph descriptor for its accepted KernelStage replay; the object hash remains pinned to the original checkpoint and staged artifact.",
        "All ordinary missing modules are recovered from their exact accepted producer artifacts and recorded with source SHA-256 and checkpoint .olean SHA-256.",
        "",
        "The full export must still authenticate/compile the dependency-closed object package and preserve the original theorem/parent roster.",
    ]
    (output / "README.md").write_text("\n".join(summary) + "\n")
    shutil.rmtree(tmp, ignore_errors=True)
    shutil.rmtree(work, ignore_errors=True)

    if audit_log.returncode != 0 or final_inventory.get("missing") or final_inventory.get("ambiguous") or final_inventory.get("cycles"):
        print(json.dumps({
            "missing": final_inventory.get("missing", []),
            "ambiguous": final_inventory.get("ambiguous", []),
            "cycles": final_inventory.get("cycles", []),
        }, indent=2))
        return 2
    print(json.dumps({
        "resolved_module_count": final_inventory.get("resolved_module_count"),
        "import_edge_count": final_inventory.get("import_edge_count"),
        "source_modules": len(module_map),
        "audit_returncode": audit_log.returncode,
        "manifest_traversal_returncode": overlay.returncode,
        "manifest": str(manifest_path),
    }, indent=2))
    return 0 if overlay.returncode == 0 else 3

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"canonical37 source-bank preflight failed: {exc}", file=sys.stderr)
        raise
