#!/usr/bin/env python3
"""Package and consume an explicitly object-backed, accepted Canonical37 root.

This is not a standalone source rebuild. Its trust anchor is the exact original
source-accepted checkpoint, authenticated before extracting native imports.
The final theorem is re-elaborated at its pinned source revision and freshly
imported with its exact axiom profile. New successor proofs must still pass
their existing source and kernel gates.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tempfile

import canonical37_archive_transport as transport
from canonical37_acceptance_checkpoint import THEOREMS, ALLOWED
from canonical37_export_checkpoint import ROOT_MODULE, ROOT_THEOREM, RAW47_TABLE
from canonical37_native_graph import reachable, module_rel
from successor_delta import audit_import

REPO = Path(__file__).resolve().parents[1]
NAME = "canonical37-authenticated-object-closure"
MODE = "accepted-checkpoint-native-object-closure"
SOURCE = "im-results/agent29-raw47-after-raw112/Raw47Canonical37AfterRaw112.lean"
FULL_RECEIPT = "raw47-after-raw112-canonical37.json"
CLAIM = {"theorem": ROOT_THEOREM, "parent_table": RAW47_TABLE, "weighted_bound": 6766859}
require, read, write, sha = transport.require, transport.read, transport.write, transport.sha


def transport_evidence(checkpoint, receipt):
    require(receipt["original"] == transport.ORIGINAL and
            receipt["scope"] == "authenticated-object-subset" and
            receipt["checkpoint_sha256"] == sha(checkpoint) and
            receipt["schema_version"] == 1, "wrong authenticated transport receipt")
    transport.check_metadata(transport.ORIGINAL, *receipt["original_metadata"],
                             require_live=False)
    if receipt["transport"] == "preserved":
        require(receipt["wrapper"] == transport.WRAPPER, "wrong wrapper pin")
        transport.check_metadata(transport.WRAPPER, *receipt["wrapper_metadata"],
                                 wrapper=True, require_live=False)
        require(receipt["preservation"] == {
            "mode": "byte-identical archive preservation; not new kernel acceptance",
            "original_run_id": str(transport.ORIGINAL["run_id"]),
            "original_artifact_id": str(transport.ORIGINAL["artifact_id"]),
            "original_archive_digest": transport.ORIGINAL["digest"],
            "original_archive_size": transport.ORIGINAL["size"],
            "proof_source_revision": transport.ORIGINAL["proof_revision"],
        }, "wrong preserved identity")
    else:
        require(receipt["transport"] == "original" and receipt["wrapper"] is None,
                "wrong archive transport mode")
    m = read(checkpoint)
    require(m["artifact_name"] == transport.NAME and m["schema_version"] == 1
            and m["run_id"] == str(transport.ORIGINAL["run_id"])
            and m["proof_source_revision"] == transport.ORIGINAL["proof_revision"]
            and m["acceptance"] == receipt["accepted_root"], "wrong original proof identity")
    files = {f["path"]: f for f in m["files"]}
    require(len(files) == len(m["files"]), "duplicate original inventory paths")
    require(receipt["original_file_count"] == len(files), "wrong original inventory count")
    return m, files


def accepted_profiles(full, m):
    require(full["source_revision"] == transport.ORIGINAL["proof_revision"]
            and full["previous_residual_count"] == 38
            and full["remaining_residual_count"] == 37
            and full["exact_at_champion_score"] == ROOT_THEOREM
            and full["raw47_accepted_run_id"] == 46068688341
            and full["raw47_accepted_parent"]["table"] == RAW47_TABLE,
            "wrong source-accepted root receipt")
    require(full["root_olean_sha256"] == m["acceptance"]["root_sha256"]
            and full["source_sha256"] == m["acceptance"]["source_sha256"],
            "wrong accepted root/source pin")
    profiles = full["theorems"]
    require(THEOREMS <= profiles.keys() and all(isinstance(a, list) and set(a) <= ALLOWED
            for a in profiles.values()), "forbidden or incomplete accepted axiom profile")
    return profiles


def verify_profiles(log, profiles):
    output = log.read_text()
    for name, expected in profiles.items():
        matches = re.findall(re.escape("'" + name + "'") +
                             r" depends on axioms: \[([^\]]*)\]", output)
        if matches:
            require(len(matches) == 1, f"duplicate axiom profile {name}")
            actual = {a.strip() for a in matches[0].split(",") if a.strip()}
        else:
            require("'" + name + "' does not depend on any axioms" in output,
                    f"missing axiom profile {name}")
            actual = set()
        require(actual == set(expected), f"changed source axiom profile {name}: {actual}")


def source_recheck(source, linked, profiles, log):
    with tempfile.TemporaryDirectory(prefix="canonical37-root-source-") as tmp:
        tmp = Path(tmp)
        local = tmp / (ROOT_MODULE + ".lean")
        shutil.copy2(source, local)
        proc = subprocess.run(["lean", local.name], cwd=tmp,
                              env={**os.environ, "LEAN_PATH": str(linked.resolve())},
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log.write_text(proc.stdout)
        require(proc.returncode == 0, f"root source re-elaboration failed: {log}")
        verify_profiles(log, profiles)


def export(checkpoint, output):
    checkpoint, output = checkpoint.resolve(), output.resolve()
    receipt = read(checkpoint / "archive-transport-receipt.json")
    m, files = transport_evidence(checkpoint / "checkpoint.json", receipt)
    full_path = checkpoint / "evidence" / FULL_RECEIPT
    require(sha(full_path) == files["evidence/" + FULL_RECEIPT]["sha256"], "root receipt hash")
    full = read(full_path)
    profiles = accepted_profiles(full, m)
    root_rel = PurePosixPath(m["acceptance"]["root"])
    linked = checkpoint / root_rel.parent
    graph = read(checkpoint / "native-object-graph.json")
    require(graph["root"] == ROOT_MODULE, "wrong native root")
    require(ROOT_MODULE in graph["modules"], "missing native root")
    source = REPO / SOURCE
    require(source.is_file() and sha(source) == full["source_sha256"],
            "current root source differs from exact accepted source; restore pinned revision")
    output.mkdir(parents=True, exist_ok=False)
    evidence = output / "evidence"
    evidence.mkdir()
    shutil.copy2(checkpoint / "checkpoint.json", evidence / "original-checkpoint.json")
    shutil.copy2(checkpoint / "archive-transport-receipt.json", evidence / "archive-transport-receipt.json")
    shutil.copy2(full_path, evidence / FULL_RECEIPT)
    shutil.copy2(source, evidence / (ROOT_MODULE + ".lean"))
    entries = []
    for name, entry in sorted(graph["modules"].items()):
        rel = module_rel(name)
        original = (root_rel.parent / rel).as_posix()
        obj = linked / rel
        pin = files[original]
        require(obj.is_file() and sha(obj) == pin["sha256"], f"object pin mismatch: {name}")
        dest = output / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        os.link(obj, dest)
        entries.append({"module": name, "olean_path": rel, "olean_sha256": pin["sha256"],
                        "checkpoint_path": original, "imports": entry["imports"],
                        "declarations": entry["declarations"], "source_kind": "accepted-object"})
    require(sha(output / (ROOT_MODULE + ".olean")) == full["root_olean_sha256"],
            "packaged root differs")
    native, std, version = reachable(ROOT_MODULE, lambda m: output / module_rel(m),
                                     lambda m: (output / module_rel(m)).is_file(),
                                     progress=lambda n,q: print(f"Packaged native objects {n}",flush=True))
    require(native == graph["modules"] and std == graph["standard_imports"] and
            version == graph["lean_version"], "packaged native closure differs from restored graph")
    source_recheck(evidence / (ROOT_MODULE + ".lean"), output, profiles, evidence / "root-source-recheck.log")
    audit_import(output, ROOT_MODULE + ".olean", profiles, evidence / "fresh-import.log")
    revision = subprocess.check_output(["git","rev-parse","HEAD"], cwd=REPO, text=True).strip()
    require(os.environ.get("GITHUB_SHA", revision) == revision, "packager revision mismatch")
    manifest = {
        "schema_version": 2, "artifact_name": NAME, "mode": MODE, "claim": CLAIM,
        "proof_source_revision": transport.ORIGINAL["proof_revision"],
        "packager_revision": revision, "workflow_run_id": os.environ["GITHUB_RUN_ID"],
        "lean_version": version, "roots": [{"module": ROOT_MODULE}],
        "modules": entries, "module_count": len(entries), "standard_imports": std,
        "evidence_sha256": {p.name: sha(p) for p in evidence.iterdir()},
    }
    write(output / "manifest.json", manifest)
    write(output / "closure_receipt.json", {
        "schema_version": 2, "artifact_name": NAME, "mode": MODE,
        "manifest_sha256": sha(output / "manifest.json"), "theorem": ROOT_THEOREM,
        "previous_residual_count": 38, "remaining_residual_count": 37,
        "module_count": len(entries), "original_run_id": transport.ORIGINAL["run_id"],
        "proof_source_revision": transport.ORIGINAL["proof_revision"],
        "packager_revision": revision, "workflow_run_id": manifest["workflow_run_id"],
        "root_sha256": full["root_olean_sha256"], "axioms": profiles,
        "scope": "native import closure of an already source-accepted proof, not standalone source rebuild",
    })
    print(f"PASS: accepted Canonical37 fresh source recheck and native import; {len(entries)} modules",flush=True)


def verify_canonical37_object(run_id, downloaded, work):
    """Independently authenticate the explicit object-backed artifact for successors."""
    downloaded, work = Path(downloaded).resolve(), Path(work).resolve()
    run = transport.api(f"actions/runs/{run_id}")
    require(run["status"] == "completed" and run["conclusion"] == "success"
            and run["path"].split("@")[0] == transport.WRAPPER["workflow"],
            "wrong object-closure producer")
    jobs = transport.api(f"actions/runs/{run_id}/jobs?per_page=100")["jobs"]
    matches = [j for j in jobs if j["name"] == "restore_object_closure"]
    require(len(matches) == 1 and matches[0]["conclusion"] == "success",
            "object closure producer did not succeed")
    artifacts = transport.api(f"actions/runs/{run_id}/artifacts")["artifacts"]
    matches = [a for a in artifacts if a["name"] == NAME and not a["expired"]]
    require(len(matches) == 1, "missing or ambiguous object closure artifact")
    artifact = matches[0]
    manifest_path = downloaded / "manifest.json"
    manifest, receipt = read(manifest_path), read(downloaded / "closure_receipt.json")
    require(manifest["schema_version"] == receipt["schema_version"] == 2
            and manifest["artifact_name"] == receipt["artifact_name"] == NAME
            and manifest["mode"] == receipt["mode"] == MODE
            and manifest["claim"] == CLAIM
            and manifest["proof_source_revision"] == receipt["proof_source_revision"] == transport.ORIGINAL["proof_revision"]
            and manifest["packager_revision"] == receipt["packager_revision"] == run["head_sha"]
            and str(manifest["workflow_run_id"]) == str(receipt["workflow_run_id"]) == str(run_id)
            and receipt["manifest_sha256"] == sha(manifest_path)
            and receipt["previous_residual_count"] == 38 and receipt["remaining_residual_count"] == 37
            and receipt["theorem"] == ROOT_THEOREM and receipt["original_run_id"] == transport.ORIGINAL["run_id"],
            "object closure identity mismatch")
    evidence = downloaded / "evidence"
    expected = {"original-checkpoint.json","archive-transport-receipt.json",FULL_RECEIPT,
                ROOT_MODULE+".lean","root-source-recheck.log","fresh-import.log"}
    require(set(manifest["evidence_sha256"]) == expected and
            {p.name for p in evidence.iterdir()} == expected, "wrong evidence set")
    for name, digest in manifest["evidence_sha256"].items():
        require(sha(evidence / name) == digest, f"evidence mismatch {name}")
    m, files = transport_evidence(evidence / "original-checkpoint.json",
                                  read(evidence / "archive-transport-receipt.json"))
    full_path = evidence / FULL_RECEIPT
    require(sha(full_path) == files["evidence/" + FULL_RECEIPT]["sha256"], "root receipt mismatch")
    full = read(full_path)
    profiles = accepted_profiles(full, m)
    require(receipt["axioms"] == profiles and receipt["root_sha256"] == full["root_olean_sha256"],
            "accepted profile mismatch")
    require(sha(evidence / (ROOT_MODULE + ".lean")) == full["source_sha256"], "root source mismatch")
    verify_profiles(evidence / "root-source-recheck.log", profiles)
    root_rel = PurePosixPath(m["acceptance"]["root"])
    graph = {}
    seen = set()
    for entry in manifest["modules"]:
        name = entry["module"]
        rel = module_rel(name)
        original = (root_rel.parent / rel).as_posix()
        require(name not in graph and rel not in seen and entry["olean_path"] == rel
                and entry["checkpoint_path"] == original and entry["source_kind"] == "accepted-object"
                and entry["olean_sha256"] == files[original]["sha256"]
                and sha(downloaded / rel) == entry["olean_sha256"],
                f"object not pinned to original accepted checkpoint: {name}")
        graph[name] = {"imports": entry["imports"], "declarations": entry["declarations"]}
        seen.add(rel)
    require(len(graph) == manifest["module_count"] == receipt["module_count"]
            and seen == {p.relative_to(downloaded).as_posix() for p in downloaded.rglob("*.olean")}
            and ROOT_MODULE in graph, "wrong native object inventory")
    native, std, version = reachable(ROOT_MODULE, lambda m: downloaded / module_rel(m),
                                     lambda m: (downloaded / module_rel(m)).is_file())
    require(native == graph and std == manifest["standard_imports"]
            and version == manifest["lean_version"], "native import graph changed")
    audit_import(downloaded, ROOT_MODULE + ".olean", profiles, work / "canonical37-object-fresh-import.log")
    return {
        "run_id": run_id, "head_sha": run["head_sha"], "artifact_id": artifact["id"],
        "artifact_name": artifact["name"], "artifact_digest": artifact.get("digest"),
        "manifest_sha256": sha(manifest_path), "module_count": len(graph),
        "theorem": ROOT_THEOREM, "previous_residual_count": 38,
        "remaining_residual_count": 37, "mode": MODE,
        "original_checkpoint_run_id": transport.ORIGINAL["run_id"],
    }, full, downloaded


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkpoint", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    export(a.checkpoint, a.output)


if __name__ == "__main__":
    main()
