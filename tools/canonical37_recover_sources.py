#!/usr/bin/env python3
"""Recover the five known Canonical37 source-provider gaps.

Authenticate the exact original source transport and the accepted object.
Regenerate the three object-only producer sources in isolated pinned checkouts.
This is source recovery, not theorem compilation or a new machine decision.
"""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import zipfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
REPO_NAME = "FlareZ123/bb6"

# run, artifact, name, size, ZIP SHA-256, producer revision
PINS = {
    "raw124_0re_common": (45842536675, 15130435830, "raw124-0RE-common", 1007135523,
        "a31bfec4aa195c0ed171f0185d5c8baae4c194eb16ba6125031a46b690411245", "3a265e67cdf4d5a75e41ffa48dade25e1dfade82"),
    "raw124_0re": (45884922679, 15149067775, "raw124-0RE-source-accepted-repair-45884922679", 55548786,
        "f89ca10db12662221fb37728d7c266d8bc2fdb54911085faebffa689ea2fbcbe", "09d6f56a73dc2183c840f92febf7d628d338ec01"),
    "raw124_rc_prepared": (45887306671, 15150211363, "raw124-rc-prepared", 7138052,
        "eb0948cb4c073b426a9d8c1ae244bc1c8ff1924ddabde66e405ec443dfa9b1e4", "c85e250ec21e57c1466e774201ac2b62d1c93bd3"),
    "raw124_rc": (45887306671, 15150950633, "raw124-0lf-1rc-complete", 53615543,
        "11ced53194ddc805456c51e1c75e6c3cfe41757b49e01a3e6e7acd08f4b65775", "c85e250ec21e57c1466e774201ac2b62d1c93bd3"),
    "raw69": (45585422842, 15007309346, "raw69-bound-certified", 13731429,
        "59ed35c0a1477fd402efc26c36a04d5bbf73d33558a9e2985525c836ce405023", "748b52c544dec5d432888f59afbdcb15a68b37d9"),
    "raw73": (45584889944, 15008541852, "raw73-bound-certified", 12195179,
        "3bf907a782e40c0b914efd61c678c29fedd86ee0d270a91a8c0b93534ac913fb", "6b646833d5796ba29c9bca26efbfec8df3e729f0"),
    "raw78": (45585432166, 15007424155, "raw78-bound-certified", 15370372,
        "81aa9e8207e73eb71ed0afcfc5a40a68ef6295f4f22941efcffc7c75bc5b5c87", "748b52c544dec5d432888f59afbdcb15a68b37d9"),
}
SPECIAL_PROVIDERS = {"raw124_0re", "raw124_rc", "raw69", "raw73", "raw78"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(args: list[str], cwd: Path = REPO, capture: bool = False):
    return subprocess.run(args, cwd=cwd, check=True, text=True,
                          capture_output=capture)


def api(endpoint: str) -> dict:
    return json.loads(run(["gh", "api", f"repos/{REPO_NAME}/{endpoint}"],
                          capture=True).stdout)


def recovery_zip(key: str, scratch: Path, artifacts: dict) -> Path:
    run_id, artifact_id, name, size, digest, revision = PINS[key]
    meta = api(f"actions/artifacts/{artifact_id}")
    if (meta["id"] != artifact_id or meta["name"] != name or meta["expired"]
            or meta["size_in_bytes"] != size or meta["digest"] != "sha256:" + digest
            or meta["workflow_run"]["id"] != run_id
            or meta["workflow_run"]["head_sha"] != revision):
        raise RuntimeError(f"{key}: immutable artifact metadata mismatch")
    producer = api(f"actions/runs/{run_id}")
    if producer["head_sha"] != revision:
        raise RuntimeError(f"{key}: producer revision mismatch")
    # Common preparation succeeded in a partially failed original run.
    # Its source hash is also authenticated by the successful repair receipt.
    if key != "raw124_0re_common" and producer["conclusion"] != "success":
        raise RuntimeError(f"{key}: accepted producer did not succeed")
    scratch.mkdir(parents=True, exist_ok=True)
    path = scratch / f"{artifact_id}.zip"
    with path.open("wb") as stream:
        subprocess.run(["gh", "api", f"repos/{REPO_NAME}/actions/artifacts/{artifact_id}/zip"],
                       cwd=REPO, stdout=stream, check=True)
    if path.stat().st_size != size or file_sha(path) != digest:
        raise RuntimeError(f"{key}: downloaded ZIP mismatch")
    artifacts[key] = {
        "key": key, "run_id": run_id, "artifact_id": artifact_id,
        "name": name, "size_in_bytes": size, "digest": "sha256:" + digest,
        "expired": False, "head_sha": revision,
    }
    return path


def member(archive: zipfile.ZipFile, basename: str) -> str:
    hits = [entry.filename for entry in archive.infolist()
            if not entry.is_dir() and Path(entry.filename).name == basename]
    if len(hits) != 1:
        raise RuntimeError(f"expected exactly one {basename} in ZIP; found {hits}")
    return hits[0]


def read(archive: zipfile.ZipFile, basename: str) -> bytes:
    return archive.read(member(archive, basename))


def record(key: str, path: str, artifacts: dict) -> dict:
    meta = artifacts[key]
    return {
        "provider": key,
        "producer_run_id": meta["run_id"],
        "producer_revision": meta["head_sha"],
        "artifact_id": meta["artifact_id"],
        "artifact_name": meta["name"],
        "artifact_digest": meta["digest"],
        "source_path": path,
    }


def publish(module: str, payload: bytes, source_sha: str, object_sha: str,
            pins: dict, generated: Path, records: dict, provenance: dict) -> None:
    if sha(payload) != source_sha:
        raise RuntimeError(f"{module}: source hash mismatch")
    pin = pins.get(module)
    if not pin or pin["olean_sha256"] != object_sha:
        raise RuntimeError(f"{module}: accepted checkpoint object hash mismatch")
    target = generated / (module + ".lean")
    if target.exists() and file_sha(target) != source_sha:
        raise RuntimeError(f"{module}: nonidentical source collision")
    target.write_bytes(payload)
    records[module] = {
        **provenance, "bank_path": target.name, "source_sha256": source_sha,
        "accepted_olean_sha256": object_sha,
    }
    print(f"Recovered {module} with exact source and checkpoint object hashes", flush=True)


def original_checksum(archive: zipfile.ZipFile, filename: str) -> str:
    lines = read(archive, "RAW124_SOURCE.sha256").decode().splitlines()
    matches = [line.split()[0] for line in lines if len(line.split()) == 2
               and Path(line.split()[1].lstrip("*")).name == filename]
    if len(matches) != 1:
        raise RuntimeError(f"0RE original checksum not unique: {filename}")
    return matches[0]


def recover_0re(modules: list[str], scratch: Path, generated: Path,
                records: dict, artifacts: dict, pins: dict) -> None:
    if set(modules) != {"Raw124B0REData"}:
        raise RuntimeError(f"unexpected 0RE source selection: {modules}")
    module = modules[0]
    repair_path = recovery_zip("raw124_0re", scratch, artifacts)
    common_path = recovery_zip("raw124_0re_common", scratch, artifacts)
    revision = PINS["raw124_0re_common"][5]
    with zipfile.ZipFile(repair_path) as repair, zipfile.ZipFile(common_path) as common:
        split_bytes = read(repair, "SPLIT_MANIFEST.json")
        split = json.loads(split_bytes)
        if split["source_commit"] != revision or split["branch"] != "0RE":
            raise RuntimeError("0RE stable-source receipt mismatch")
        if any(read(a, "SOURCE_COMMIT").decode().strip() != revision for a in (common, repair)):
            raise RuntimeError("0RE original source revision mismatch")
        name = module + ".lean"
        source_member = member(common, name)
        expected = split["stable_source_sha256"][name]
        if any(original_checksum(a, name) != expected for a in (common, repair)):
            raise RuntimeError("0RE original source checksum mismatch")
        obj_sha = sha(read(repair, module + ".olean"))
        publish(module, common.read(source_member), expected, obj_sha, pins,
                generated, records, {
                    **record("raw124_0re_common", source_member, artifacts),
                    "artifact_member_path": source_member,
                    "accepted_artifact_id": artifacts["raw124_0re"]["artifact_id"],
                    "accepted_artifact_digest": artifacts["raw124_0re"]["digest"],
                    "accepted_producer_revision": artifacts["raw124_0re"]["head_sha"],
                    "stable_manifest_sha256": sha(split_bytes),
                })


def recover_rc(modules: list[str], scratch: Path, generated: Path,
               records: dict, artifacts: dict, pins: dict) -> None:
    final_path = recovery_zip("raw124_rc", scratch, artifacts)
    prepared_path = recovery_zip("raw124_rc_prepared", scratch, artifacts)
    with zipfile.ZipFile(final_path) as final, zipfile.ZipFile(prepared_path) as prepared:
        manifest_bytes = read(final, "manifest.json")
        plan_bytes = read(prepared, "plan.json")
        manifest = json.loads(manifest_bytes)
        plan = json.loads(plan_bytes)
        if manifest["proof_source_revision"] != PINS["raw124_rc"][5] or manifest["claim"] != {
            "theorem": "BB6.Agent12Raw124ZeroLF1RC.bound_all",
            "parent_table": "1RB---_1RC---_0RD---_1LD1RE_---1LF_1RC0LF",
            "weighted_bound": 108667,
        }:
            raise RuntimeError("RC final receipt mismatch")
        if manifest["source_sha256"] != plan["sources"]:
            raise RuntimeError("RC prepared plan differs from accepted final source map")
        for module in modules:
            source_member = member(prepared, module + ".lean")
            source_sha = manifest["source_sha256"][module + ".lean"]
            obj_sha = manifest["objects"][module + ".olean"]
            if sha(read(final, module + ".olean")) != obj_sha:
                raise RuntimeError(f"{module}: RC object receipt mismatch")
            publish(module, prepared.read(source_member), source_sha, obj_sha, pins,
                    generated, records, {
                        **record("raw124_rc_prepared", source_member, artifacts),
                        "artifact_member_path": source_member,
                        "accepted_artifact_id": artifacts["raw124_rc"]["artifact_id"],
                        "accepted_artifact_digest": artifacts["raw124_rc"]["digest"],
                        "accepted_manifest_sha256": sha(manifest_bytes),
                        "prepared_plan_sha256": sha(plan_bytes),
                    })


def recover_generated(key: str, modules: list[str], scratch: Path, generated: Path,
                      records: dict, artifacts: dict, pins: dict) -> None:
    """Reproduce only the source-generation phase of the accepted producer."""
    archive_path = recovery_zip(key, scratch, artifacts)
    raw = key.removeprefix("raw")
    revision = PINS[key][5]
    checkout = scratch / "pinned-checkout"
    run(["git", "worktree", "add", "--detach", str(checkout), revision])
    try:
        if run(["git", "rev-parse", "HEAD"], cwd=checkout, capture=True).stdout.strip() != revision:
            raise RuntimeError(f"{key}: wrong generator checkout")
        directory = checkout / "im-results" / f"agent21-tnf-raw{raw}"
        unpack = checkout / "im-results/agent13-coverage/unpack.py"
        generator = directory / "prepare.py"
        run([sys.executable, str(unpack)], cwd=checkout)
        run([sys.executable, str(generator)], cwd=checkout)
        with zipfile.ZipFile(archive_path) as archive:
            manifest_bytes = read(archive, "manifest.json")
            manifest = json.loads(manifest_bytes)
            claim = manifest["claim"]
            if (manifest["proof_source_revision"] != revision
                    or claim["theorem"] != f"BB6.Agent21Raw{raw}.all_completions"
                    or claim["weighted_bound"] != 7014
                    or "4.36.0-rc2" not in manifest["lean_version"]):
                raise RuntimeError(f"{key}: accepted generator manifest mismatch")
            entries = {entry["module"]: entry for entry in manifest["modules"]}
            if len(entries) != len(manifest["modules"]):
                raise RuntimeError(f"{key}: duplicate manifest module")
            for module in modules:
                entry = entries[module]
                path = directory / (module + ".lean")
                if not path.is_file():
                    raise RuntimeError(f"{module}: pinned generator did not emit source")
                obj_sha = entry["olean_sha256"]
                if sha(read(archive, module + ".olean")) != obj_sha:
                    raise RuntimeError(f"{module}: producer object receipt mismatch")
                publish(module, path.read_bytes(), entry["source_sha256"], obj_sha,
                        pins, generated, records, {
                            **record(key, str(path.relative_to(checkout)), artifacts),
                            "source_generation": "pinned producer unpack.py + prepare.py; no Lean replay",
                            "generator_sha256": file_sha(generator),
                            "accepted_manifest_sha256": sha(manifest_bytes),
                        })
    finally:
        run(["git", "worktree", "remove", "--force", str(checkout)])


def recover(key: str, modules: list[str], scratch: Path, generated: Path,
            records: dict, artifacts: dict, checkpoint_pins: dict) -> None:
    if key == "raw124_0re":
        recover_0re(modules, scratch, generated, records, artifacts, checkpoint_pins)
    elif key == "raw124_rc":
        recover_rc(modules, scratch, generated, records, artifacts, checkpoint_pins)
    elif key in ("raw69", "raw73", "raw78"):
        recover_generated(key, modules, scratch, generated, records, artifacts, checkpoint_pins)
    else:
        raise ValueError(f"not a special source provider: {key}")
