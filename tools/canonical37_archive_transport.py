#!/usr/bin/env python3
"""Restore the original accepted Canonical37 archive, including its preserved wrapper.

Transport pins are independent of the bytes being unpacked. Full restore calls
the existing acceptance checkpoint verifier. An explicitly object-backed
restore selects only the accepted import root and validation evidence, checking
each extracted member against the authenticated original checkpoint inventory.
Neither operation makes a source-completeness or new Cover claim.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import tempfile
import zipfile

from canonical37_acceptance_checkpoint import NAME, validate, verify
from canonical37_export_checkpoint import ROOT_MODULE

REPO = "FlareZ123/bb6"
ORIGINAL = {
    "run_id": 46373501248,
    "head_sha": "f74b764bf271fec93df0107c5a1ef7c1fc8441c5",
    "proof_revision": "808ca87221663ea0f96308c7aab2af865d071de4",
    "artifact_id": 15359505751,
    "name": NAME,
    "size": 27562269913,
    "digest": "sha256:3b7bd6a5bc9ab6e4bc24a4697866799fab8bda241a83daf206ce17f77401af47",
    "workflow": ".github/workflows/agent10-raw112-after-raw39.yml",
}
WRAPPER = {
    "run_id": 47328981013,
    "head_sha": "0001ebae602bf683b07dfeae42e041da996a76c9",
    "artifact_id": 15841525339,
    "name": "canonical37-accepted-original-archive",
    "size": 27587031634,
    "digest": "sha256:e3772f41906cd7409b7b0655f77454837747baca50076bdfad9ca792dc5e06d2",
    "workflow": ".github/workflows/agent40-canonical37-export-resume.yml",
}
WRAPPER_FILES = {
    "original.zip", "checkpoint.json", "preservation.json",
    "acceptance-run.json", "acceptance-jobs.json", "acceptance-artifact.json",
}
ORIGINAL_STEPS = {
    32: ("Source-accept complete Raw47 Cover on the Raw112 Canonical38 lineage", "success"),
    33: ("Preserve source-accepted Canonical37 before source preparation", "success"),
    34: ("Run actions/upload-artifact@v4", "success"),
    43: ("Prepare Canonical37 export sources", "failure"),
}
WRAPPER_STEPS = {
    3: ("Authenticate exact accepted checkpoint producer and artifact", "success"),
    4: ("Download and hash original archive bytes (no Lean replay)", "success"),
    5: ("Preserve exact original archive before source extraction", "success"),
    6: ("Record renewed archive identity", "success"),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(Path(path).read_text())


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def write(path, data):
    Path(path).write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def api(endpoint):
    return json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{REPO}/{endpoint}"], text=True))


def check_metadata(pin, run, jobs, artifact, *, wrapper=False, require_live=True):
    require(run["id"] == pin["run_id"] and run["head_sha"] == pin["head_sha"]
            and run["head_branch"] == "main" and run["status"] == "completed"
            and run["path"].split("@")[0] == pin["workflow"]
            and run["conclusion"] == ("success" if wrapper else "failure"),
            "wrong producer run")
    job_name = "preserve_accepted_archive" if wrapper else "consume"
    matches = [j for j in jobs["jobs"] if j["name"] == job_name]
    require(len(matches) == 1, "wrong producer job set")
    job = matches[0]
    require(job["status"] == "completed"
            and job["conclusion"] == ("success" if wrapper else "failure"),
            "wrong producer job result")
    steps = {s["number"]: (s["name"], s["conclusion"]) for s in job["steps"]}
    for n, expected in (WRAPPER_STEPS if wrapper else ORIGINAL_STEPS).items():
        require(steps.get(n) == expected, f"wrong producer step {n}")
    require(artifact["id"] == pin["artifact_id"]
            and artifact["name"] == pin["name"]
            and artifact["size_in_bytes"] == pin["size"]
            and artifact["digest"] == pin["digest"]
            and artifact["workflow_run"]["id"] == pin["run_id"]
            and artifact["workflow_run"]["head_sha"] == pin["head_sha"],
            "wrong artifact metadata")
    require(not require_live or artifact["expired"] is False, "artifact expired")


def live_metadata(pin, wrapper=False):
    run = api(f"actions/runs/{pin['run_id']}")
    jobs = api(f"actions/runs/{pin['run_id']}/jobs?per_page=100")
    artifact = api(f"actions/artifacts/{pin['artifact_id']}")
    check_metadata(pin, run, jobs, artifact, wrapper=wrapper)
    return run, jobs, artifact


def check_archive(path, pin):
    require(path.is_file() and not path.is_symlink(), "archive is not a regular file")
    require(path.stat().st_size == pin["size"], "archive byte length mismatch")
    require("sha256:" + sha(path) == pin["digest"], "archive SHA-256 mismatch")


def wrapper_receipt(root):
    require({p.name for p in root.iterdir()} == WRAPPER_FILES,
            "wrong preserved wrapper members")
    require(all(p.is_file() and not p.is_symlink() for p in root.iterdir()),
            "non-regular preserved member")
    embedded = tuple(read(root / f"acceptance-{kind}.json")
                     for kind in ("run", "jobs", "artifact"))
    check_metadata(ORIGINAL, *embedded, require_live=False)
    receipt = read(root / "preservation.json")
    require(receipt == {
        "mode": "byte-identical archive preservation; not new kernel acceptance",
        "original_run_id": str(ORIGINAL["run_id"]),
        "original_artifact_id": str(ORIGINAL["artifact_id"]),
        "original_archive_digest": ORIGINAL["digest"],
        "original_archive_size": ORIGINAL["size"],
        "proof_source_revision": ORIGINAL["proof_revision"],
    }, "wrong preservation receipt")
    check_archive(root / "original.zip", ORIGINAL)
    with zipfile.ZipFile(root / "original.zip") as z:
        require(z.read("checkpoint.json") == (root / "checkpoint.json").read_bytes(),
                "wrapper checkpoint differs from original archive")
    return receipt, embedded


def fetch_original(temp, transport):
    if transport == "original":
        metadata = live_metadata(ORIGINAL)
        archive = temp / "original.zip"
        require(shutil.disk_usage(temp).free > ORIGINAL["size"] + 1024**3,
                "insufficient disk for original archive")
        with archive.open("xb") as f:
            subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{ORIGINAL['artifact_id']}/zip"],
                           stdout=f, check=True)
        check_archive(archive, ORIGINAL)
        return archive, {"transport": "original", "original_metadata": list(metadata)}
    metadata = live_metadata(WRAPPER, wrapper=True)
    require(shutil.which("bsdtar"), "install libarchive-tools for streamed wrapper extraction")
    require(shutil.disk_usage(temp).free > ORIGINAL["size"] + 1024**3,
            "insufficient disk for preserved inner archive")
    # Hash the complete outer byte stream while extracting just the six known
    # paths. The original ZIP is the only large compressed copy retained.
    h = hashlib.sha256()
    size = 0
    downloader = subprocess.Popen(
        ["gh", "api", f"repos/{REPO}/actions/artifacts/{WRAPPER['artifact_id']}/zip"],
        stdout=subprocess.PIPE)
    assert downloader.stdout is not None
    unpacker = subprocess.Popen(
        ["bsdtar", "-xf", "-", "-C", str(temp), "--no-same-owner",
         "--no-same-permissions", *sorted(WRAPPER_FILES)], stdin=subprocess.PIPE)
    assert unpacker.stdin is not None
    try:
        for chunk in iter(lambda: downloader.stdout.read(1024**2), b""):
            size += len(chunk)
            h.update(chunk)
            unpacker.stdin.write(chunk)
        unpacker.stdin.close()
        require(downloader.wait() == 0 and unpacker.wait() == 0, "wrapper stream failed")
    finally:
        if downloader.poll() is None:
            downloader.kill()
            downloader.wait()
        if unpacker.poll() is None:
            unpacker.kill()
            unpacker.wait()
    require(size == WRAPPER["size"] and "sha256:" + h.hexdigest() == WRAPPER["digest"],
            "preserved outer archive byte length or digest mismatch")
    preservation, embedded = wrapper_receipt(temp)
    return temp / "original.zip", {
        "transport": "preserved",
        "wrapper_metadata": list(metadata),
        "original_metadata": list(embedded),
        "preservation": preservation,
    }


def safe_member(name):
    p = PurePosixPath(name)
    require(p.parts and not p.is_absolute() and ".." not in p.parts
            and "\\" not in name and p.as_posix() == name,
            f"unsafe archive member: {name}")
    return p


def check_inventory(z):
    members = {}
    for info in z.infolist():
        if info.is_dir():
            safe_member(info.filename.rstrip("/"))
            continue
        name = info.filename
        safe_member(name)
        require(name not in members, f"duplicate archive member: {name}")
        mode = (info.external_attr >> 16) & 0xFFFF
        require(not stat.S_ISLNK(mode) and (stat.S_IFMT(mode) in (0, stat.S_IFREG)),
                f"non-regular ZIP member: {name}")
        members[name] = info
    require("checkpoint.json" in members, "missing checkpoint inventory")
    raw = z.read("checkpoint.json")
    m = json.loads(raw)
    require(m["schema_version"] == 1 and m["artifact_name"] == NAME
            and m["run_id"] == str(ORIGINAL["run_id"])
            and m["proof_source_revision"] == ORIGINAL["proof_revision"],
            "wrong checkpoint identity")
    inventory = {}
    for entry in m["files"]:
        name = entry["path"]
        safe_member(name)
        require(name not in inventory and name != "checkpoint.json",
                f"duplicate inventory member: {name}")
        require(name in members and members[name].file_size == entry["size"]
                and re.fullmatch(r"[a-f0-9]{64}", entry["sha256"]),
                f"inventory metadata mismatch: {name}")
        inventory[name] = entry
    require(set(inventory) | {"checkpoint.json"} == set(members),
            "archive and checkpoint inventories differ")
    return raw, m, inventory


def select_objects(m, inventory):
    root = safe_member(m["acceptance"]["root"])
    require(root.name == ROOT_MODULE + ".olean" and root.parts[0] == "canonical"
            and root.as_posix() in inventory, "wrong accepted object root")
    parent = root.parent
    selected = set()
    for name in inventory:
        p = PurePosixPath(name)
        if p.parts[0] == "evidence" or name == "Raw39Canonical40Bridge.lean":
            selected.add(name)
        elif p.parts[0] == "raw47-kernel-replay" and p.suffix != ".olean":
            selected.add(name)
        elif p.is_relative_to(parent) and p.suffix == ".olean":
            rel = p.relative_to(parent).with_suffix("")
            if all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", x) for x in rel.parts):
                selected.add(name)
    require(root.as_posix() in selected, "accepted root not selected")
    return selected


def extract_checkpoint(archive, target, *, object_subset=False):
    with zipfile.ZipFile(archive) as z:
        raw, m, inventory = check_inventory(z)
        selected = select_objects(m, inventory) if object_subset else set(inventory)
        target.mkdir(parents=False, exist_ok=False)
        (target / "checkpoint.json").write_bytes(raw)
        extracted = set()

        def extract(name):
            p = target / name
            if name in extracted:
                return p
            require(name in selected, f"unselected archive member: {name}")
            require(shutil.disk_usage(target.parent).free > inventory[name]["size"] + 1024**3,
                    f"insufficient disk for selected member: {name}")
            p.parent.mkdir(parents=True, exist_ok=True)
            h = hashlib.sha256()
            count = 0
            with z.open(name) as src, p.open("xb") as dst:
                for chunk in iter(lambda: src.read(1024**2), b""):
                    h.update(chunk)
                    count += len(chunk)
                    dst.write(chunk)
            require(count == inventory[name]["size"] and h.hexdigest() == inventory[name]["sha256"],
                    f"checkpoint payload mismatch: {name}")
            extracted.add(name)
            return p

        if object_subset:
            # Follow the real native import DAG from the accepted root.
            # Unrelated producer downloads remain in the authenticated ZIP.
            from canonical37_native_graph import reachable, module_rel
            for name in sorted(selected):
                if not name.endswith(".olean"):
                    extract(name)
            parent = PurePosixPath(m["acceptance"]["root"]).parent
            def member(module):
                return (parent / module_rel(module)).as_posix()
            native, std, version = reachable(
                ROOT_MODULE, lambda module: extract(member(module)),
                lambda module: member(module) in selected,
                progress=lambda n,q: print(f"Native reachable objects: {n}; queue {q}",flush=True))
            # The original acceptance validator checks the complete selected
            # conservative-extension module set, including unused members.
            report = read(target / "raw47-kernel-replay" / "report.json")
            for module in report["selected_producer_modules"]:
                extract(member(module))
            write(target / "native-object-graph.json", {
                "root": ROOT_MODULE, "lean_version": version, "standard_imports": std,
                "modules": native,
            })
        else:
            need = sum(inventory[n]["size"] for n in selected)
            require(shutil.disk_usage(target.parent).free > need + 1024**3,
                    f"insufficient disk: full checkpoint needs {need} bytes")
            for name in sorted(selected):
                extract(name)
    if object_subset:
        require(validate(target, ORIGINAL["proof_revision"]) == m["acceptance"],
                "accepted checkpoint validation mismatch")
    else:
        verify(target, str(ORIGINAL["run_id"]), ORIGINAL["proof_revision"])
    return m, len(extracted)


def restore(target, transport, object_subset):
    target = target.resolve()
    require(not target.exists(), "restore target already exists")
    with tempfile.TemporaryDirectory(prefix="canonical37-transport-", dir=target.parent) as temp:
        archive, receipt = fetch_original(Path(temp), transport)
        m, count = extract_checkpoint(archive, target, object_subset=object_subset)
        receipt.update({
            "schema_version": 1,
            "scope": "authenticated-object-subset" if object_subset else "full-accepted-checkpoint",
            "original": ORIGINAL,
            "wrapper": WRAPPER if transport == "preserved" else None,
            "checkpoint_sha256": sha(target / "checkpoint.json"),
            "selected_file_count": count,
            "original_file_count": len(m["files"]),
            "accepted_root": m["acceptance"],
        })
        write(target / "archive-transport-receipt.json", receipt)
    print(json.dumps({k: v for k, v in receipt.items() if not k.endswith("metadata")}, sort_keys=True),
          flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--target", type=Path, required=True)
    p.add_argument("--transport", choices=("original", "preserved"), required=True)
    p.add_argument("--object-subset", action="store_true")
    a = p.parse_args()
    restore(a.target, a.transport, a.object_subset)


if __name__ == "__main__":
    main()
