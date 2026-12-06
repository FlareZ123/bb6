#!/usr/bin/env python3
"""Archive/reimport additive successor closures after existing source gates.

A delta preserves an already accepted theorem's import environment. It does
not establish a new Cover, replay declarations, or authenticate a remote run.
Call the existing source/parent authentication gates first and retain their
artifact identities. Reimport requires independently obtained manifest pins.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from immutable_object_views import hardlink_object, require_space, allocated_inventory

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STAGES = {
    42: (37, 36, "agent10-raw42-after-raw47", "Raw42AfterCanonical37Conditional",
         "Raw42KernelBridge", "Raw42Canonical36AfterRaw47", "canonical36-raw42-after-raw47.json"),
    43: (36, 35, "agent25-raw43", "Raw43AfterCanonical36Conditional",
         "Raw43KernelBridge", "Raw43Canonical35AfterRaw42", "canonical35-raw43-after-raw42.json"),
    49: (35, 34, "agent49-raw49-integration", "Raw49AfterCanonical35Conditional",
         "Raw49KernelBridge", "Raw49Canonical34AfterRaw43KernelBridge",
         "canonical34-raw49-after-raw43.json"),
    46: (34, 33, "agent12-raw46", "Raw46AfterCanonical34Conditional",
         "Raw46KernelBridge", "Raw46Canonical33AfterRaw49",
         "canonical33-raw46-after-raw49.json"),
}
AGENT_BY_RAW = {42: "Agent10", 43: "Agent25", 49: "Agent49", 46: "Agent12"}
PREDECESSOR_RECEIPT_KEY = {
    43: "raw42_predecessor_sha256",
    49: "raw43_predecessor_sha256",
    46: "raw49_predecessor_sha256",
}
RAW46_CLAIM = {
    "theorem": "BB6.Agent12Raw46.cover",
    "parent_table": "1RB---_1RC---_0RD---_1LD0LC_------_------",
    "weighted_bound": 120000,
}
RAW46_MEMBERSHIP = "Raw46Canonical37Conditional"

def validate_raw46_parent(receipt, manifest):
    parent = receipt["raw46_parent"]
    require({k: parent.get(k) for k in RAW46_CLAIM} == RAW46_CLAIM,
            "wrong exact Raw46 parent receipt")
    require(manifest.get("claim") == RAW46_CLAIM, "wrong exact Raw46 parent manifest")
    require(parent.get("run_id") == 47368274713 and parent.get("artifact_id") == 15859157581,
            "wrong pinned Raw46 parent producer")
    require(manifest.get("workflow", {}).get("run_id") == str(parent["run_id"]),
            "wrong Raw46 manifest producer run")



def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def write(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def safe(path):
    p = Path(path)
    require(not p.is_absolute() and p.parts and ".." not in p.parts, f"unsafe path: {path}")
    return p


def module_path(module):
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", module),
            f"unsupported module name: {module}")
    return Path(module.replace(".", "/") + ".olean")


def copy(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)


def link(src, dst):
    hardlink_object(src, dst)


def base_objects(base, manifest_pin):
    manifest = base / "manifest.json"
    require(sha(manifest) == manifest_pin, "base manifest pin mismatch")
    m = read(manifest)
    receipt = read(base / "closure_receipt.json")
    require(receipt["manifest_sha256"] == manifest_pin and receipt["remaining_residual_count"] == 37,
            "base receipt is not Canonical37")
    out = {}
    for entry in m["modules"]:
        rel = safe(entry["olean_path"])
        require(rel == module_path(entry["module"]), f"object/module path mismatch: {rel}")
        require(rel.as_posix() not in out, f"duplicate base object: {rel}")
        obj = base / rel
        require(sha(obj) == entry["olean_sha256"], f"base object mismatch: {rel}")
        out[rel.as_posix()] = entry["olean_sha256"]
    require(len(out) == m["module_count"], "base module count mismatch")
    return out


def inventory(root):
    return {p.relative_to(root).as_posix(): sha(p) for p in sorted(root.rglob("*"))
            if p.is_file() and p != root / "delta.json"}


def verify_delta(directory, pin, prev_pin, remaining, objects, prev_receipt=None):
    path = directory / "delta.json"
    require(sha(path) == pin, f"delta pin mismatch: {directory}")
    d = read(path)
    require(d["schema_version"] == 1 and d["predecessor_manifest_sha256"] == prev_pin,
            "wrong predecessor manifest")
    require(d["previous_residual_count"] == remaining and d["remaining_residual_count"] == remaining - 1,
            "wrong roster edge")
    matches = [(raw, stage) for raw, stage in STAGES.items() if stage[0] == remaining]
    require(len(matches) == 1, "unsupported successor roster")
    raw, stage = matches[0]
    final, receipt_name = stage[5], stage[6]
    expected_theorem = "BB6." + AGENT_BY_RAW[raw] + final + ".exact_at_champion_score"
    require(d["root"] == final + ".olean" and d["theorem"] == expected_theorem,
            "wrong successor root identity")
    require(inventory(directory) == d["files"], "delta file inventory mismatch")
    receipt_path = directory / "evidence" / receipt_name
    receipt = read(receipt_path)
    require(sha(receipt_path) == d["source_receipt_sha256"] and
            receipt["source_revision"] == d["source_revision"] and
            receipt["exact_at_champion_score"] == d["theorem"] and
            receipt["axioms"] == d["axioms"] and
            receipt["root_sha256" if raw == 42 else "root_olean_sha256"] == d["root_sha256"],
            "source receipt mismatch")
    require(d["theorem"] in d["axioms"] and all(set(a) <= ALLOWED for a in d["axioms"].values()),
            "receipt axiom gate failed")
    if raw != 42 and prev_receipt is not None:
        require(receipt[PREDECESSOR_RECEIPT_KEY[raw]] == prev_receipt,
                "wrong predecessor receipt")
    if raw == 46:
        mf = directory / "evidence" / "parent-manifest.json"
        require(sha(mf) == receipt["raw46_parent"]["manifest_sha256"],
                "Raw46 parent manifest pin mismatch")
        validate_raw46_parent(receipt, read(mf))
        require(d["parent"] == receipt["raw46_parent"], "Raw46 parent receipt mismatch")
        replay = read(directory / "evidence" / "replay" / "report.json")
        require(replay["complete"] and replay["staged_root"] == receipt["raw46_transport"]["staged_root"],
                "Raw46 transport mismatch")
        by_module = {e["module"]: e for e in d["new_modules"]}
        for module in (RAW46_MEMBERSHIP, stage[3], stage[4], final):
            require(module in by_module and by_module[module]["source_kind"] == "checked-source",
                    f"missing Raw46 checked source: {module}")
            require(by_module[module]["olean_sha256"] == receipt["source_roots"][module + ".olean"],
                    f"Raw46 checked object receipt mismatch: {module}")
    require(d["predecessor_objects"] == objects, "delta base inventory mismatch")
    added = {}
    for e in d["new_modules"]:
        rel = module_path(e["module"]).as_posix()
        require(rel not in objects and rel not in added, f"non-additive module: {rel}")
        require(d["files"].get("objects/" + rel) == e["olean_sha256"], f"missing object: {rel}")
        require(d["files"].get(e["source_path"]) == e["source_sha256"], f"missing source: {rel}")
        added[rel] = e["olean_sha256"]
    require(set(added) == {p[len("objects/"):] for p in d["files"] if p.startswith("objects/")},
            "delta object set mismatch")
    require(d["root"] in added and added[d["root"]] == d["root_sha256"], "missing successor root")
    return d, {**objects, **added}


REMOTE_WORKFLOW = ".github/workflows/agent10-raw42-after-canonical37.yml"
REMOTE_STEPS = {
    42: ("consume", "Authenticate and consume Raw42 on Canonical37",
         "Export and fresh-import Canonical36 delta"),
    43: ("consume", "Consume Raw43 on the same source-checked Canonical36",
         "Export and fresh-import Canonical35 delta"),
    49: ("consume", "Transport and source-check Raw49 on Canonical35",
         "Export and fresh-import Canonical34 delta"),
    46: ("raw46", "Consume accepted Raw46 parent on authenticated Canonical34",
         "Export and fresh-import Canonical33 delta"),
}


def authenticate_remote_delta(directory, pin, run_id, raw, api_json):
    """Authenticate a previously exported delta; full inventory/import follows.

    A producer may fail *after* source acceptance and delta upload. Require
    the exact completed source/export steps and unique live artifact instead
    of relying on overall workflow success or accepting an arbitrary revision.
    The pin is obtained independently from the producer's export log.
    """
    directory = Path(directory)
    require(re.fullmatch(r"[a-f0-9]{64}", pin or "") is not None,
            "independent successor delta pin required")
    require(sha(directory / "delta.json") == pin, "remote delta pin mismatch")
    d = read(directory / "delta.json")
    before, after, _, _, _, _, receipt_name = STAGES[raw]
    endpoint = f"repos/FlareZ123/bb6/actions/runs/{run_id}"
    run = api_json(endpoint)
    require(run["status"] == "completed" and run["event"] == "workflow_dispatch"
            and run["path"].split("@")[0] == REMOTE_WORKFLOW,
            "wrong completed successor producer")
    job_name, source_step, export_step = REMOTE_STEPS[raw]
    jobs = api_json(endpoint + "/jobs?per_page=100")["jobs"]
    matches = [j for j in jobs if j["name"] == job_name]
    require(len(matches) == 1, "missing or ambiguous successor job")
    for step in (source_step, export_step):
        ss = [s for s in matches[0]["steps"] if s["name"] == step]
        require(len(ss) == 1 and ss[0]["conclusion"] == "success",
                f"producer did not accept {step}")
    name = f"canonical{after}-kernel-delta"
    artifacts = api_json(endpoint + "/artifacts")["artifacts"]
    matches = [a for a in artifacts if a["name"] == name and not a["expired"]]
    require(len(matches) == 1, "missing or ambiguous successor artifact")
    artifact = matches[0]
    require(str(d["workflow_run_id"]) == str(run_id)
            and d["source_revision"] == run["head_sha"]
            and d["artifact_name"] == name
            and d["previous_residual_count"] == before
            and d["remaining_residual_count"] == after,
            "remote successor identity mismatch")
    receipt_path = directory / "evidence" / receipt_name
    require(sha(receipt_path) == d["source_receipt_sha256"]
            and read(receipt_path)["source_revision"] == run["head_sha"],
            "remote successor source receipt mismatch")
    return {"run_id": int(run_id), "head_sha": run["head_sha"],
            "artifact_id": artifact["id"], "artifact_name": name,
            "artifact_digest": artifact.get("digest"), "delta_sha256": pin,
            "source_receipt_sha256": d["source_receipt_sha256"],
            "remaining_residual_count": after}


def load_chain(base, base_pin, deltas, pins):
    require(len(deltas) == len(pins), "one pin per delta required")
    objects = base_objects(base, base_pin)
    prev_pin, remaining = base_pin, 37
    chain = []
    for directory, pin in zip(deltas, pins):
        d, objects = verify_delta(directory, pin, prev_pin, remaining, objects,
                                  chain[-1]["source_receipt_sha256"] if chain else None)
        chain.append(d)
        prev_pin, remaining = pin, d["remaining_residual_count"]
    return objects, chain


def audit_import(linked, root, axioms, log):
    module = Path(root).with_suffix("").as_posix().replace("/", ".")
    require(module_path(module).as_posix() == root, "invalid audit root")
    require(axioms and all(set(a) <= ALLOWED for a in axioms.values()), "unapproved axioms")
    for name in axioms:
        module_path(name)  # the same restricted identifier syntax
    with tempfile.TemporaryDirectory(prefix="successor-audit-") as tmp:
        source = Path(tmp) / "Audit.lean"
        source.write_text("import " + module + "\n" + "".join(
            f"#check {name}\n#print axioms {name}\n" for name in sorted(axioms)))
        proc = subprocess.run(["lean", "Audit.lean"], cwd=tmp,
                              env={**os.environ, "LEAN_PATH": str(linked.resolve())},
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(proc.stdout)
    require(proc.returncode == 0, f"fresh import failed: {log}")
    for name, expected in axioms.items():
        pattern = re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]*)\]"
        matches = re.findall(pattern, proc.stdout)
        if matches:
            require(len(matches) == 1, f"duplicate axiom print for {name}")
            actual = {a.strip() for a in matches[0].split(",") if a.strip()}
        else:
            require("'" + name + "' does not depend on any axioms" in proc.stdout,
                    f"missing axiom print: {name}")
            actual = set()
        require(actual == set(expected), f"axiom profile changed: {name}: {actual}")


def materialize(base, base_pin, deltas, pins, target):
    objects, chain = load_chain(base, base_pin, deltas, pins)
    target.mkdir(parents=True, exist_ok=False)
    require_space(target, "before fresh import view")
    base_map = base_objects(base, base_pin)
    for rel in base_map:
        link(base / rel, target / rel)
    for directory, d in zip(deltas, chain):
        for e in d["new_modules"]:
            rel = module_path(e["module"])
            link(directory / "objects" / rel, target / rel)
    require({p.relative_to(target).as_posix(): sha(p) for p in target.rglob("*.olean")} == objects,
            "reconstructed object inventory mismatch")
    if chain:
        d = chain[-1]
        audit_import(target, d["root"], d["axioms"], target / "import-audit.log")
    return chain


def index_objects(tool, linked, paths, work):
    listing = work / "object-index-input.txt"
    listing.write_text("".join(str(linked / p) + "\n" for p in sorted(paths)))
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    raw = subprocess.check_output([str(tool), "index", str(listing)], text=True,
                                  env={**os.environ, "LEAN_PATH": str(linked), "LEAN_SYSROOT": str(sysroot)})
    index = {}
    for line in raw.splitlines():
        item = json.loads(line)
        rel = Path(item["path"]).relative_to(linked).as_posix()
        require(rel not in index, f"duplicate indexed object: {rel}")
        index[rel] = item["imports"]
    require(set(index) == set(paths), "native object index does not match delta")
    return index, sysroot


def export(args):
    raw = args.raw
    before, after, folder, cond, bridge, final, receipt_name = STAGES[raw]
    repo, linked, work, output = (p.resolve() for p in (args.repo, args.linked, args.work, args.output))
    prior = [p.resolve() for p in args.delta]
    objects, chain = load_chain(linked, args.base_pin, prior, args.delta_pin)
    require((chain[-1]["remaining_residual_count"] if chain else 37) == before, "wrong export predecessor")
    receipt_path = work / "evidence" / receipt_name
    receipt = read(receipt_path)
    require(receipt["previous_residual_count"] == before and receipt["remaining_residual_count"] == after,
            "receipt roster edge mismatch")
    root = final + ".olean"
    root_sha = receipt["root_sha256" if raw == 42 else "root_olean_sha256"]
    theorem = receipt["exact_at_champion_score"]
    require(theorem == "BB6." + AGENT_BY_RAW[raw] + final + ".exact_at_champion_score",
            "unexpected exact theorem")
    axioms = receipt["axioms"]
    require(theorem in axioms and all(set(a) <= ALLOWED for a in axioms.values()), "receipt axiom gate failed")
    require(sha(linked / root) == root_sha, "successor root hash mismatch")
    if raw == 42:
        require(receipt["canonical37_predecessor"]["manifest_sha256"] == args.base_pin, "unauthenticated base pin")
    else:
        predecessor_key = PREDECESSOR_RECEIPT_KEY[raw]
        require(receipt[predecessor_key] == chain[-1]["source_receipt_sha256"],
                "wrong predecessor receipt")
    require(receipt["source_revision"] == subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip(),
            "source revision mismatch")
    require(os.environ.get("GITHUB_SHA", receipt["source_revision"]) == receipt["source_revision"], "workflow revision mismatch")
    actual = {p.relative_to(linked).as_posix(): p for p in linked.rglob("*.olean")}
    require(set(objects) <= set(actual), "predecessor object disappeared")
    require(all(sha(actual[p]) == digest for p, digest in objects.items()), "predecessor object changed")
    added = sorted(set(actual) - set(objects))
    require(root in added, "root absent from additive delta")
    output.mkdir(parents=True, exist_ok=False)
    if output.stat().st_dev != linked.stat().st_dev:
        raise OSError("delta output and accepted object bank must share a filesystem")
    require_space(output, "before successor delta export")
    meta = output / "evidence"
    meta.mkdir()
    copy(receipt_path, meta / receipt_name)
    parent = receipt[f"raw{raw}_parent"]
    manifests = list(args.parent_artifact.resolve().rglob("manifest.json"))
    require(len(manifests) == 1 and sha(manifests[0]) == parent["manifest_sha256"], "parent manifest pin mismatch")
    manifest = read(manifests[0])
    if raw == 46:
        validate_raw46_parent(receipt, manifest)
    producer_root = manifests[0].parent / "compiled" if raw == 46 else manifests[0].parent
    producer = {e["module"]: e for e in manifest["modules"]}
    require(len(producer) == manifest["module_count"], "producer manifest duplicates")
    copy(manifests[0], meta / "parent-manifest.json")
    # Retain the full exact producer source closure; unlike compiled objects,
    # these compress well and allow reconstruction after artifact expiration.
    for module, e in sorted(producer.items()):
        rel = module_path(module).with_suffix(".lean")
        src = producer_root / rel
        require(sha(src) == e["source_sha256"], f"producer source mismatch {module}")
        copy(src, output / "producer-sources" / rel)
    replay = work / f"raw{raw}-kernel-replay"
    report = read(replay / "report.json")
    require(report["complete"], "incomplete native replay")
    transport_key = "raw46_transport" if raw == 46 else "transport"
    require(report["staged_root"] == receipt[transport_key]["staged_root"], "replay root mismatch")
    stages = {c["stage"]: c for c in report.get("chunks", [])}
    for p in sorted(replay.glob("*")):
        if p.is_file() and (p.name in {"report.json", "relocation.txt", "module-index.jsonl", "producer-objects.txt", "affected-objects.txt"} or p.name.endswith((".imports.txt", ".objects.txt"))):
            copy(p, meta / "replay" / p.name)
    tool = work / "kernel-tool" / "kernelstage"
    for name in ("KernelStage.lean", "KernelStage.c"):
        copy(tool.parent / name, meta / "kernel-tool" / name)
    index, sysroot = index_objects(tool, linked, added, meta)
    cond_source = repo / "im-results" / folder / (cond + ".lean")
    if raw == 49:
        cond_source = repo / "im-results" / "agent24-raw49-canonical35" / (cond + ".lean")
    exact_sources = {cond: cond_source,
                     bridge: work / (bridge + ".lean"),
                     final: (work / (final + ".lean") if raw == 42 else repo / "im-results" / folder / (final + ".lean"))}
    if raw == 49:
        exact_sources["Raw49Canonical37Membership"] = (
            repo / "im-results" / "agent19-raw49-c80" / "Raw49Canonical37Membership.lean")
    if raw == 46:
        exact_sources[RAW46_MEMBERSHIP] = repo / "im-results" / folder / (RAW46_MEMBERSHIP + ".lean")
        for module, source in exact_sources.items():
            require(source.is_file(), f"missing Raw46 checked source: {module}")
            rel = module_path(module).as_posix()
            require(rel in added and sha(actual[rel]) == receipt["source_roots"][rel],
                    f"Raw46 checked object receipt mismatch: {module}")
    entries = []
    for rel in added:
        module = Path(rel).with_suffix("").as_posix().replace("/", ".")
        require(module_path(module).as_posix() == rel, f"invalid module path {rel}")
        imports = index[rel]
        for dep in imports:
            p = module_path(dep)
            require(p.as_posix() in actual or (sysroot / "lib" / "lean" / p).is_file(), f"missing import {module}: {dep}")
        digest = sha(actual[rel])
        source_rel = Path("sources") / module_path(module).with_suffix(".lean")
        source_out = output / source_rel
        source_out.parent.mkdir(parents=True, exist_ok=True)
        if module in exact_sources:
            copy(exact_sources[module], source_out)
            kind = "checked-source"
        elif module in stages:
            stage = stages[module]
            require(stage["olean_sha256"] == digest, f"replay object mismatch {module}")
            require((replay / (module + ".imports.txt")).read_text().splitlines() == imports,
                    f"replay imports mismatch {module}")
            source_out.write_text("-- Native kernel replay descriptor; not a compilable reproduction of declarations.\n" +
                                  "-- " + json.dumps(stage, sort_keys=True) + "\n" +
                                  "".join("import " + dep + "\n" for dep in imports))
            kind = "kernel-replay-descriptor"
        else:
            e = producer[module]
            require(e["olean_sha256"] == digest, f"non-replay producer object mismatch {module}")
            source_rel = Path("producer-sources") / module_path(module).with_suffix(".lean")
            source_out = output / source_rel
            kind = "producer-source"
        link(actual[rel], output / "objects" / rel)
        entries.append({"module": module, "olean_sha256": digest, "imports": imports,
                        "source_kind": kind, "source_path": source_rel.as_posix(), "source_sha256": sha(source_out)})
    require(all(m in producer for stage in stages.values() for m in stage["source_modules"]),
            "native replay references unknown producer source")
    d = {"schema_version": 1, "source_revision": receipt["source_revision"],
         "workflow_run_id": os.environ.get("GITHUB_RUN_ID"), "artifact_name": f"canonical{after}-kernel-delta",
         "previous_residual_count": before, "remaining_residual_count": after,
         "predecessor_manifest_sha256": args.delta_pin[-1] if prior else args.base_pin,
         "predecessor_objects": objects, "source_receipt_sha256": sha(receipt_path),
         "root": root, "root_sha256": root_sha, "theorem": theorem, "axioms": axioms,
         "parent": parent, "kernel_stage_binary_sha256": sha(tool), "new_modules": entries,
         "files": inventory(output)}
    write(output / "delta.json", d)
    pin = sha(output / "delta.json")
    allocated_inventory(linked, output, work, args.parent_artifact)
    with tempfile.TemporaryDirectory(prefix="successor-reimport-", dir=output.parent) as temp:
        fresh = Path(temp) / "linked"
        materialize(linked, args.base_pin, prior + [output], args.delta_pin + [pin], fresh)
        copy(fresh / "import-audit.log", meta / "import-audit.log")
        print((fresh / "import-audit.log").read_text())
    # The import audit used the same archived object bytes; include its exact
    # transcript in the final manifest, then validate the final inventory.
    d["files"] = inventory(output)
    write(output / "delta.json", d)
    pin = sha(output / "delta.json")
    verify_delta(output, pin, d["predecessor_manifest_sha256"], before, objects,
                 chain[-1]["source_receipt_sha256"] if chain else None)
    print(f"PASS: Canonical{after} additive delta ({len(entries)} modules); delta.json sha256={pin}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for cmd in ("export", "reimport"):
        p = sub.add_parser(cmd)
        p.add_argument("--base-pin", required=True)
        p.add_argument("--delta", type=Path, action="append", default=[])
        p.add_argument("--delta-pin", action="append", default=[])
        p.add_argument("--linked", type=Path, required=True)
        p.add_argument("--output", type=Path, required=True)
        if cmd == "export":
            p.add_argument("--raw", type=int, choices=STAGES, required=True)
            p.add_argument("--repo", type=Path, default=Path.cwd())
            p.add_argument("--work", type=Path, required=True)
            p.add_argument("--parent-artifact", type=Path, required=True)
    a = parser.parse_args()
    if a.command == "export":
        export(a)
    else:
        materialize(a.linked.resolve(), a.base_pin, [p.resolve() for p in a.delta], a.delta_pin, a.output.resolve())


if __name__ == "__main__":
    main()
