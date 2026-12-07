#!/usr/bin/env python3
"""Transport the accepted Raw49 parent into the authenticated Canonical35 environment."""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
A10 = HERE.parent / "agent10-raw42-after-raw47"
A11 = HERE.parent / "agent11-raw39"
A19 = HERE.parent / "agent19-raw49-c80"
A24 = HERE.parent / "agent24-raw49-canonical35"
A25 = HERE.parent / "agent25-raw43"
A7 = HERE.parent / "agent7-raw49-transfer"
sys.path.insert(0, str(A7))

RAW49_TRANSFER_RUN = 46273928926
RAW49_TRANSFER_HEAD = "3258817fa41ac69bc21342a23eb832dd7ff2ea36"
RAW49_BUILD_TRANSFER_BLOB_SHA = "e9d2926f2bc6ed33a16305bc8850dbc408c524dc"
RAW49_PREPARE_TRANSFER_BLOB_SHA = "ee69fbfbfab6a5cbf9686fd65323877e4083057a"
RAW49_PARENT_TABLE = "1RB---_1RC---_0RD---_1LD1RC_------_------"
PARENT_THEOREM = "BB6.Agent7Raw49Complete.cover"
PARENT_LITERAL = "BB6.Agent7Raw49Cut.parent"
MEMBERSHIP_NS = "BB6.Agent19Raw49Canonical37Membership"
CONDITIONAL_NS = "BB6.Agent24Raw49AfterCanonical35Conditional"
BRIDGE_NS = "BB6.Agent49Raw49KernelBridge"
FINAL_NS = "BB6.Agent49Raw49Canonical34AfterRaw43KernelBridge"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

MEMBERSHIP_TARGETS = [
    MEMBERSHIP_NS + ".p49_literal",
    MEMBERSHIP_NS + ".p49_root",
    MEMBERSHIP_NS + ".p49_count38",
    MEMBERSHIP_NS + ".p49_id38",
    MEMBERSHIP_NS + ".p49_distinct_p47",
    MEMBERSHIP_NS + ".p49_count37",
    MEMBERSHIP_NS + ".p49_id37",
]
CONDITIONAL_TARGETS = [
    CONDITIONAL_NS + ".parent_count35",
    CONDITIONAL_NS + ".parent_id35",
    CONDITIONAL_NS + ".parent_root",
    CONDITIONAL_NS + ".count34",
    CONDITIONAL_NS + ".removed_parent_absent",
    CONDITIONAL_NS + ".conditional_sound",
    CONDITIONAL_NS + ".conditional_exact_at_champion",
]
BRIDGE_TARGETS = [BRIDGE_NS + ".cover"]
FINAL_TARGETS = [
    FINAL_NS + ".literal_eq_parent",
    FINAL_NS + ".p49_cover",
    FINAL_NS + ".count34",
    FINAL_NS + ".sound_integrated",
    FINAL_NS + ".sound_at",
    FINAL_NS + ".exact_at_champion_score",
]


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def read(path: Path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def write(path: Path, value):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n",
                          encoding="utf-8")


def one_file(root: Path, name: str) -> Path:
    hits = list(Path(root).rglob(name))
    assert len(hits) == 1, (root, name, [str(p) for p in hits])
    return hits[0]


def load_raw42_consumer():
    sys.path.insert(0, str(A10))
    spec = importlib.util.spec_from_file_location("a49_raw42_consumer", A10 / "consume.py")
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


def load_raw43_consumer():
    sys.path.insert(0, str(A25))
    spec = importlib.util.spec_from_file_location(
        "a49_raw43_consumer", A25 / "consume_after_raw42.py")
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


def authenticate_run_artifact(api_json, run_id: int, name: str,
                              expected_id=None, expected_digest=None):
    endpoint = f"repos/FlareZ123/bb6/actions/runs/{run_id}"
    run = api_json(endpoint)
    assert run["status"] == "completed" and run["conclusion"] == "success", run
    artifacts = api_json(endpoint + "/artifacts")["artifacts"]
    matches = [a for a in artifacts if a["name"] == name and not a["expired"]]
    assert len(matches) == 1, (run_id, name, matches)
    item = matches[0]
    if expected_id is not None:
        assert int(item["id"]) == int(expected_id), (name, item["id"], expected_id)
    if expected_digest is not None:
        assert item.get("digest") == expected_digest, (name, item.get("digest"), expected_digest)
    return {
        "run_id": run_id,
        "run_head_sha": run["head_sha"],
        "workflow_path": run["path"],
        "artifact_id": item["id"],
        "artifact_name": item["name"],
        "artifact_digest": item.get("digest"),
        "size_in_bytes": item.get("size_in_bytes"),
        "expires_at": item.get("expires_at"),
    }


def authenticate_raw49_artifacts(api_json):
    pinned_path = A24 / "raw49-artifact-manifest.json"
    pinned = read(pinned_path)
    assert pinned["source_revision"] == RAW49_TRANSFER_HEAD
    parent = pinned["parent_cover"]
    assert parent["run_id"] == RAW49_TRANSFER_RUN
    assert parent["conclusion"] == "success"
    assert parent["theorem"] == PARENT_THEOREM
    assert parent["weighted_bound"] == 7014
    deps = pinned["dependencies"]

    base_spec = deps["progress97_base"]
    delta_spec = deps["progress95_delta"]
    witness_spec = deps["common_witnesses"]
    aggregate_spec = deps["aggregate"]
    base = authenticate_run_artifact(
        api_json, base_spec["run_id"], base_spec["name"],
        base_spec["artifact_id"], base_spec["sha256"])
    delta = authenticate_run_artifact(
        api_json, delta_spec["run_id"], delta_spec["name"],
        delta_spec["artifact_id"], delta_spec["sha256"])
    assert base["size_in_bytes"] == base_spec["size_bytes"]
    assert delta["size_in_bytes"] == delta_spec["size_bytes"]

    transfer_run = api_json(f"repos/FlareZ123/bb6/actions/runs/{RAW49_TRANSFER_RUN}")
    assert transfer_run["status"] == "completed" and transfer_run["conclusion"] == "success"
    assert transfer_run["path"] == ".github/workflows/agent7-raw49-transfer.yml"
    assert transfer_run["head_sha"] == RAW49_TRANSFER_HEAD
    artifacts = api_json(
        f"repos/FlareZ123/bb6/actions/runs/{RAW49_TRANSFER_RUN}/artifacts")["artifacts"]
    live = {a["name"]: a for a in artifacts if not a["expired"]}
    child_specs = deps["child_shards"]
    expected_children = {item["name"]: item for item in child_specs}
    expected = set(expected_children) | {witness_spec["name"], aggregate_spec["name"]}
    assert len(child_specs) == 19 and set(live) == expected, (
        set(live) - expected, expected - set(live))
    children = []
    for name, spec in sorted(expected_children.items()):
        item = live[name]
        assert int(item["id"]) == int(spec["artifact_id"]), (name, item["id"], spec["artifact_id"])
        assert item.get("digest") == spec["sha256"], (name, item.get("digest"), spec["sha256"])
        assert item["size_in_bytes"] == spec["size_bytes"], (name, item["size_in_bytes"], spec["size_bytes"])
        assert spec["run_id"] == RAW49_TRANSFER_RUN and not spec["expired"]
        children.append({
            "run_id": RAW49_TRANSFER_RUN,
            "run_head_sha": transfer_run["head_sha"],
            "artifact_id": item["id"],
            "artifact_name": item["name"],
            "artifact_digest": item.get("digest"),
            "size_in_bytes": item.get("size_in_bytes"),
            "expires_at": item.get("expires_at"),
        })

    def transfer_artifact(spec):
        item = live[spec["name"]]
        assert int(item["id"]) == int(spec["artifact_id"])
        assert item.get("digest") == spec["sha256"]
        assert item["size_in_bytes"] == spec["size_bytes"]
        assert spec["run_id"] == RAW49_TRANSFER_RUN and not spec["expired"]
        return {
            "run_id": RAW49_TRANSFER_RUN,
            "run_head_sha": transfer_run["head_sha"],
            "artifact_id": item["id"],
            "artifact_name": item["name"],
            "artifact_digest": item.get("digest"),
            "size_in_bytes": item.get("size_in_bytes"),
            "expires_at": item.get("expires_at"),
        }

    return {
        "pinned_manifest_path": str(pinned_path.relative_to(REPO)),
        "pinned_manifest_sha256": sha(pinned_path),
        "parent_cover": parent,
        "base": base,
        "delta": delta,
        "witness": transfer_artifact(witness_spec),
        "children": children,
        "aggregate": transfer_artifact(aggregate_spec),
    }

def discover_shard_roots(directory: Path, expected_names):
    """Match pinned artifact wrappers, not the nested Lean import directory."""
    directory = Path(directory).resolve()
    found = {}
    for obj in directory.rglob("Raw49C*All.olean"):
        rel = obj.relative_to(directory)
        assert len(rel.parts) >= 2, f"unwrapped child object: {obj}"
        artifact = rel.parts[0]
        assert artifact in expected_names, f"unpinned child artifact: {obj}"
        root = obj.parent
        assert root in (directory / artifact, directory / artifact / "raw49children"), (
            "unexpected nested import root", str(root))
        assert found.setdefault(artifact, root) == root, (
            "multiple import roots in artifact", artifact, str(root))
    assert set(found) == set(expected_names), (
        "missing or extra child artifacts", sorted(set(expected_names) - set(found)),
        sorted(set(found) - set(expected_names)))
    # Match the original producer join (lexically sorted absolute import roots).
    return sorted(found.values(), key=str)


def unique_producer_files(ordered_roots):
    selected = {}
    duplicate_versions = []
    for root in ordered_roots:
        for obj in sorted(Path(root).rglob("*.olean")):
            assert obj.parent == Path(root), f"unexpected nested Lean object path: {obj}"
            module = obj.stem
            if module not in selected:
                selected[module] = obj
            elif sha(obj) != sha(selected[module]):
                duplicate_versions.append({
                    "module": module,
                    "selected": str(selected[module]),
                    "selected_sha256": sha(selected[module]),
                    "ignored": str(obj),
                    "ignored_sha256": sha(obj),
                })
    return selected, duplicate_versions


def import_closure(index_path: Path, root_module: str):
    index = {}
    for line in Path(index_path).read_text(encoding="utf-8").splitlines():
        item = json.loads(line)
        index[Path(item["path"]).stem] = item
    order = []
    seen = set()

    def visit(module):
        if module in seen or module not in index:
            return
        seen.add(module)
        for dep in index[module]["imports"]:
            visit(dep)
        order.append(module)

    visit(root_module)
    assert root_module in seen
    return order, index


def make_parent_union(work: Path, producer_map, closure, duplicate_versions,
                      aggregate_source: Path, aggregate_object: Path,
                      source_revision: str):
    union = work / "raw49-parent-union"
    union.mkdir(parents=True, exist_ok=False)
    entries = []
    origins = {}
    for module in closure:
        assert "." not in module and "/" not in module, f"unexpected nested module name: {module}"
        obj = aggregate_object if module == "Raw49Complete" else producer_map[module]
        src = aggregate_source if module == "Raw49Complete" else obj.with_suffix(".lean")
        assert obj.is_file(), obj
        assert src.is_file(), (module, src)
        rel_obj = Path(module + ".olean")
        rel_src = Path(module + ".lean")
        out_obj = union / rel_obj
        out_src = union / rel_src
        out_obj.symlink_to(obj.resolve())
        out_src.symlink_to(src.resolve())
        entries.append({
            "module": module,
            "olean_path": rel_obj.as_posix(),
            "olean_sha256": sha(out_obj),
            "source_sha256": sha(out_src),
        })
        origins[module] = {
            "object_source": str(obj),
            "source_source": str(src),
            "olean_sha256": sha(out_obj),
            "source_sha256": sha(out_src),
        }
    manifest = {
        "schema_version": 1,
        "artifact_name": "raw49-parent-source-union",
        "proof_source_revision": source_revision,
        "workflow": {"run_id": RAW49_TRANSFER_RUN,
                     "path": ".github/workflows/agent7-raw49-transfer.yml"},
        "claim": {"theorem": PARENT_THEOREM,
                  "parent_table": RAW49_PARENT_TABLE,
                  "weighted_bound": 7014},
        "source_revision_policy": "per-module source and object SHA256 pins; original base, delta, witness and child run identities are recorded in the receipt raw49_artifacts inventory",
        "modules": sorted(entries, key=lambda e: e["module"]),
        "module_count": len(entries),
    }
    manifest_path = union / "manifest.json"
    write(manifest_path, manifest)
    write(union / "duplicate-module-versions.json", duplicate_versions)
    write(union / "module-origins.json", origins)
    return union, manifest, sha(manifest_path)


def make_bridge_source(work: Path, report: dict) -> Path:
    parent_name = report["root_names"][PARENT_LITERAL]
    cover_name = report["root_names"][PARENT_THEOREM]
    assert re.fullmatch(r"[A-Za-z0-9_.]+", report["staged_root"])
    assert re.fullmatch(r"[A-Za-z0-9_.]+", parent_name)
    assert re.fullmatch(r"[A-Za-z0-9_.]+", cover_name)
    bridge = work / "Raw49KernelBridge.lean"
    bridge.write_text(f"""import {report["staged_root"]}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49Raw49KernelBridge
open BB6Coverage BB6.Agent13BlankDelay
abbrev parent : PartialMachine := {parent_name}
theorem cover : Cover (WeightedBound 6766859) parent := by
  have hSmall : Cover (WeightedBound 7014) parent := {cover_name}
  refine Cover.leaf parent ?_
  intro m hm k d hk hd
  exact Nat.le_trans (hSmall.sound m hm k d hk hd) (by decide)
#print axioms cover
end BB6.Agent49Raw49KernelBridge
""", encoding="utf-8")
    return bridge


def resume_canonical35(args, work, linked, raw42_receipt, raw43_receipt,
                       raw42_receipt_path, raw43_receipt_path, api_json):
    """Authenticate and import two accepted deltas, without replaying Raw43.

    The remote run must have passed its actual source and export gates. The
    supplied C35 artifact ID/digest independently select its exact archive.
    Full predecessor/object inventories, receipt links and the final imported
    axiom profile are then checked by the existing successor materializer.
    """
    from successor_delta import authenticate_remote_delta, materialize
    from canonical37_object_closure import verify_canonical37_object

    pin35 = sha(args.raw43_work / "delta.json")
    remote35 = authenticate_remote_delta(
        args.raw43_work, pin35, args.canonical35_delta_run_id, 43, api_json)
    expected_digest = "sha256:" + args.canonical35_artifact_digest
    assert int(remote35["artifact_id"]) == args.canonical35_artifact_id, remote35
    assert remote35["artifact_digest"] == expected_digest, remote35
    assert remote35["head_sha"] == raw43_receipt["source_revision"]
    assert remote35["source_receipt_sha256"] == sha(raw43_receipt_path)

    remote36 = authenticate_remote_delta(
        args.raw42_work, args.canonical36_delta_pin,
        args.canonical36_delta_run_id, 42, api_json)
    assert remote36["head_sha"] == raw42_receipt["source_revision"]
    assert remote36["source_receipt_sha256"] == sha(raw42_receipt_path)
    # When C35 was built from an older remote C36, insist on that exact
    # producer. In-process C36/C35 exports are bound by the delta chain and
    # source receipt SHA below instead of a nonexistent remote-resume field.
    prior_resume = raw43_receipt.get("raw42_remote_resume")
    if prior_resume is not None:
        assert prior_resume == remote36, (prior_resume, remote36)

    base_receipt, _, base = verify_canonical37_object(
        args.canonical37_run_id, args.canonical37_base_dir, work)
    assert base_receipt == raw42_receipt["canonical37_predecessor"]
    base_pin = base_receipt["manifest_sha256"]
    chain = materialize(base, base_pin,
                        [args.raw42_work.resolve(), args.raw43_work.resolve()],
                        [args.canonical36_delta_pin, pin35], linked)
    assert len(chain) == 2 and chain[-1]["remaining_residual_count"] == 35
    assert chain[0]["source_receipt_sha256"] == sha(raw42_receipt_path)
    assert chain[1]["source_receipt_sha256"] == sha(raw43_receipt_path)
    for name in ("manifest.json", "closure_receipt.json"):
        shutil.copy2(base / name, linked / name)
    write(work / "evidence/canonical35-remote-resume.json", {
        "canonical37": base_receipt, "canonical36": remote36, "canonical35": remote35})
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            out.write(f"base_pin={base_pin}\n"
                      f"delta36_pin={args.canonical36_delta_pin}\n"
                      f"delta36_run_id={args.canonical36_delta_run_id}\n"
                      f"delta35_pin={pin35}\n"
                      f"delta35_run_id={args.canonical35_delta_run_id}\n")
    return remote35


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw42-work", type=Path, required=True)
    parser.add_argument("--raw43-work", type=Path, required=True)
    parser.add_argument("--linked-dir", type=Path, required=True)
    parser.add_argument("--canonical37-run-id", type=int, required=True)
    parser.add_argument("--raw42-run-id", type=int, required=True)
    parser.add_argument("--raw43-run-id", type=int, required=True)
    parser.add_argument("--raw49-base", type=Path, required=True)
    parser.add_argument("--raw49-delta", type=Path, required=True)
    parser.add_argument("--raw49-witness", type=Path, required=True)
    parser.add_argument("--raw49-shards", type=Path, required=True)
    parser.add_argument("--raw49-aggregate", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--chunk-size", type=int, default=64)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--resume-from", type=Path)
    parser.add_argument("--canonical36-delta-run-id", type=int)
    parser.add_argument("--canonical36-delta-pin")
    parser.add_argument("--canonical35-delta-run-id", type=int)
    parser.add_argument("--canonical35-artifact-id", type=int)
    parser.add_argument("--canonical35-artifact-digest")
    parser.add_argument("--canonical37-base-dir", type=Path)
    args = parser.parse_args()
    if bool(args.canonical36_delta_run_id) != bool(args.canonical36_delta_pin):
        parser.error("both Canonical36 remote producer and pin are required")
    c35_args = (args.canonical35_delta_run_id, args.canonical35_artifact_id,
                args.canonical35_artifact_digest, args.canonical37_base_dir)
    direct_resume = any(c35_args)
    if direct_resume and (not all(c35_args) or not args.canonical36_delta_run_id
                          or not re.fullmatch(r"[a-f0-9]{64}", args.canonical35_artifact_digest or "")):
        parser.error("Canonical35 resume requires its producer, artifact ID/digest, native base, and pinned Canonical36 delta")

    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    evidence = work / "evidence"
    evidence.mkdir()
    linked = args.linked_dir.resolve()
    if not direct_resume:
        assert linked.is_dir()

    raw42_receipt_path = args.raw42_work.resolve() / "evidence/canonical36-raw42-after-raw47.json"
    raw43_receipt_path = args.raw43_work.resolve() / "evidence/canonical35-raw43-after-raw42.json"
    raw42_receipt = read(raw42_receipt_path)
    raw43_receipt = read(raw43_receipt_path)
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip()
    assert os.environ.get("GITHUB_SHA", revision) == revision
    # Current Raw43 is always source-checked at this revision. An older Raw42
    # is allowed only when Raw43 carries the independently authenticated delta
    # receipt and the same exact remote producer/pin is supplied again.
    if not direct_resume:
        assert raw43_receipt["source_revision"] == revision
        if args.canonical36_delta_run_id is None:
            assert raw42_receipt["source_revision"] == revision
            assert raw43_receipt.get("raw42_remote_resume") is None
        else:
            assert raw43_receipt["raw42_remote_resume"] is not None
    assert raw42_receipt["previous_residual_count"] == 37
    assert raw42_receipt["remaining_residual_count"] == 36
    assert raw43_receipt["previous_residual_count"] == 36
    assert raw43_receipt["remaining_residual_count"] == 35
    assert raw43_receipt["raw42_predecessor_sha256"] == sha(raw42_receipt_path)
    assert raw42_receipt["canonical37_predecessor"]["run_id"] == args.canonical37_run_id
    assert raw42_receipt["raw42_parent"]["run_id"] == args.raw42_run_id
    assert raw43_receipt["raw43_parent"]["run_id"] == args.raw43_run_id

    raw42 = load_raw42_consumer()
    raw43 = load_raw43_consumer()
    api_json = raw42.a29.raw47.c.a68.api_json
    remote35 = None
    if direct_resume:
        remote35 = resume_canonical35(args, work, linked, raw42_receipt, raw43_receipt,
                                      raw42_receipt_path, raw43_receipt_path, api_json)

    raw42_root = one_file(linked, "Raw42Canonical36AfterRaw47.olean")
    raw43_root = one_file(linked, "Raw43Canonical35AfterRaw42.olean")
    assert sha(raw42_root) == raw42_receipt["root_sha256"]
    assert sha(raw43_root) == raw43_receipt["root_olean_sha256"]
    assert (linked / "Raw43KernelBridge.olean").is_file()
    assert not (linked / "Raw49Canonical37Membership.olean").exists()
    assert not (linked / "Raw49AfterCanonical35Conditional.olean").exists()

    if args.canonical36_delta_run_id is not None and not direct_resume:
        from successor_delta import authenticate_remote_delta
        receipt = authenticate_remote_delta(
            args.raw42_work, args.canonical36_delta_pin,
            args.canonical36_delta_run_id, 42, api_json)
        assert raw43_receipt["raw42_remote_resume"] == receipt
        assert receipt["head_sha"] == raw42_receipt["source_revision"]
        assert receipt["source_receipt_sha256"] == sha(raw42_receipt_path)
    artifact_meta = authenticate_raw49_artifacts(api_json)
    transfer = artifact_meta["aggregate"]
    assert transfer["run_head_sha"] == RAW49_TRANSFER_HEAD

    base_root = one_file(args.raw49_base, "Raw49Progress97.olean")
    delta_root = one_file(args.raw49_delta, "Raw49Progress95.olean")
    witness_root = one_file(args.raw49_witness, "Raw49C80Counter.olean")
    aggregate_object = one_file(args.raw49_aggregate, "Raw49Complete.olean")
    aggregate_source = one_file(args.raw49_aggregate, "Raw49Complete.lean")
    base_dir, delta_dir, witness_dir = base_root.parent, delta_root.parent, witness_root.parent
    aggregate_dir = aggregate_object.parent

    expected_shard_dirs = {item["artifact_name"] for item in artifact_meta["children"]}
    assert expected_shard_dirs == {f"raw49-transfer-child-{i}" for i in range(19)}
    shard_roots = discover_shard_roots(args.raw49_shards, expected_shard_dirs)
    child_ids = sorted(
        int(m.group(1))
        for root in shard_roots
        for obj in root.rglob("Raw49C*All.olean")
        if (m := re.fullmatch(r"Raw49C(\d+)All\.olean", obj.name)))
    build_blob = subprocess.check_output(
        ["git", "hash-object", str(A7 / "build_transfer.py")], cwd=REPO, text=True).strip()
    prepare_blob = subprocess.check_output(
        ["git", "hash-object", str(A7 / "prepare_transfer.py")], cwd=REPO, text=True).strip()
    assert build_blob == RAW49_BUILD_TRANSFER_BLOB_SHA, build_blob
    assert prepare_blob == RAW49_PREPARE_TRANSFER_BLOB_SHA, prepare_blob
    from prepare_transfer import ALL
    assert child_ids == sorted(ALL) and len(child_ids) == 95, (child_ids, sorted(ALL))

    from build_transfer import aggregate as aggregate_source_for
    expected_source = aggregate_source_for(child_ids)
    assert aggregate_source.read_text(encoding="utf-8") == expected_source, "accepted aggregate source is not the deterministic 95-child join"
    assert "theorem cover" in expected_source and "theorem residual_empty" in expected_source

    # Match the original join's Lean import precedence exactly:
    # child shards, witness bank, Progress95 delta, then Progress97 base.
    producer_map, duplicate_versions = unique_producer_files(
        [*shard_roots, witness_dir, delta_dir, base_dir, aggregate_dir])
    assert producer_map.get("Raw49Complete") == aggregate_object
    assert producer_map.get("Raw49Progress95") is not None
    assert producer_map.get("Raw49C80Counter") is not None
    producer_files = list(producer_map.values())

    from immutable_object_views import hardlink_object, merge_objects, require_space, allocated_inventory
    require_space(linked, "Raw49 before replay")
    tool = raw42.a29.raw39.compile_stage_kernel(work, linked)
    report, objects, _ = raw43.relocate_dag_chunked(
        producer_files=producer_files,
        base=linked,
        work=work / "raw49-kernel-replay",
        root_module="Raw49Complete",
        root_names=[PARENT_THEOREM, PARENT_LITERAL],
        prefix="A49Raw49Slice",
        tool=tool,
        comparator_batch=A11 / "CompareKernelImportsBatch.lean",
        allow_compatible=True,
        chunk_size=args.chunk_size,
        jobs=args.jobs,
        resume_from=args.resume_from, object_installer=hardlink_object,
        space_gate=require_space,
    )
    assert report["complete"], report
    require_space(linked, "Raw49 before immutable object merge")
    merged = merge_objects(objects, linked)
    print(f"Raw49 immutable merge: {merged} object paths", flush=True)
    allocated_inventory(linked, work)
    require_space(linked, "Raw49 before final source checks")

    module_order, module_index = import_closure(
        work / "raw49-kernel-replay/module-index.jsonl", "Raw49Complete")
    union, union_manifest, union_pin = make_parent_union(
        work, producer_map, module_order, duplicate_versions,
        aggregate_source, aggregate_object, RAW49_TRANSFER_HEAD)

    source_check = raw42.a29.raw39.source_check
    profiles = {}
    roots = {}

    def check(source: Path, names):
        root, found = source_check(source, linked, evidence, names)
        assert set(found) == set(names), (set(found), set(names))
        assert all(set(ax) <= ALLOWED for ax in found.values()), found
        roots[root.name] = sha(root)
        profiles.update(found)
        return root

    check(A19 / "Raw49Canonical37Membership.lean", MEMBERSHIP_TARGETS)
    check(A24 / "Raw49AfterCanonical35Conditional.lean", CONDITIONAL_TARGETS)
    bridge_source = make_bridge_source(work, report)
    check(bridge_source, BRIDGE_TARGETS)
    final_root = check(HERE / "Raw49Canonical34AfterRaw43KernelBridge.lean", FINAL_TARGETS)

    parent_meta = {
        "run_id": RAW49_TRANSFER_RUN,
        "head_sha": RAW49_TRANSFER_HEAD,
        "artifact_id": transfer["artifact_id"],
        "artifact_name": transfer["artifact_name"],
        "artifact_digest": transfer["artifact_digest"],
        "manifest_sha256": union_pin,
        "module_count": union_manifest["module_count"],
        "theorem": PARENT_THEOREM,
        "parent_table": RAW49_PARENT_TABLE,
        "weighted_bound": 7014,
    }
    receipt = {
        "status": "source-accepted conditional Raw49 successor of authenticated Canonical35",
        "source_revision": revision,
        "previous_residual_count": 35,
        "remaining_residual_count": 34,
        "canonical37_run_id": args.canonical37_run_id,
        "raw42_predecessor_sha256": sha(raw42_receipt_path),
        "raw43_predecessor_sha256": sha(raw43_receipt_path),
        "raw43_remote_resume": remote35,
        "raw49_artifacts": artifact_meta,
        "raw49_parent": parent_meta,
        "raw49_parent_source_union_manifest_sha256": union_pin,
        "raw49_parent_source_union_module_count": union_manifest["module_count"],
        "raw49_parent_source_sha256": sha(aggregate_source),
        "raw49_parent_original_olean_sha256": sha(aggregate_object),
        "raw49_build_transfer_blob_sha": build_blob,
        "raw49_prepare_transfer_blob_sha": prepare_blob,
        "raw49_transport": report,
        "transport": {
            "mode": report.get("mode"),
            "staged_root": report["staged_root"],
            "affected_modules": report.get("affected_modules", 0),
            "source_modules": report.get("source_modules", 0),
            "chunks": len(report.get("chunks", [])),
        },
        "raw49_duplicate_module_versions": duplicate_versions,
        "source_roots": roots,
        "root_olean_sha256": sha(final_root),
        "exact_at_champion_score": FINAL_NS + ".exact_at_champion_score",
        "axioms": profiles,
    }
    assert all(set(ax) <= ALLOWED for ax in profiles.values()), profiles
    write(evidence / "canonical34-raw49-after-raw43.json", receipt)
    write(evidence / "raw49-artifact-inventory.json", artifact_meta)
    print("PASS: authenticated Raw49 parent transported into Canonical35; 34 Covers remain", flush=True)


if __name__ == "__main__":
    main()
