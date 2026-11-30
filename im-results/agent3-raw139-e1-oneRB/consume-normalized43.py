#!/usr/bin/env python3
"""Check the normalized Raw139 44->43 seam; --champion consumes the accepted RD parent."""
import hashlib, json, os, re, subprocess, sys, zipfile
from pathlib import Path

OUT = Path(sys.argv[1]).resolve()
FULL = len(sys.argv) == 3 and sys.argv[2] == "--champion"
assert len(sys.argv) == 2 or FULL
OUT.mkdir(parents=True, exist_ok=True)
BUILD = OUT / "build"
BUILD.mkdir(exist_ok=True)
P = Path("im-results/agent3-raw139-e1-oneRB")
REPO = "FlareZ123/bb6"
LEAN_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
PINS = [
    (46277466052, 15316838548,
     "717149f79ee700f2f88eea5d122700360085a37caa6f59629f62de93c9635c55",
     "6158089ad53b2e21d55931a4cc8a8ee2d3e00795", "build",
     "BB6.Agent14F0BothNormalized.raw139_from_45"),
]
if FULL:
    PINS.append((46310206166, 15330990498,
                 "b474ee6c0677e39dfd27d272322ff533958d821de61f581d988fa486f6553864",
                 "cc47b4ccc3a8d724effc9c2acb06b9509250c182", "compiled",
                 "BB6.Agent3Raw139E1ZeroRDD0Full.champion_cover"))

def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def gh_json(endpoint):
    return json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))

def audit(log, theorem):
    rows = re.findall(r"'" + re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]", log)
    if rows:
        assert len(rows) == 1, (theorem, rows)
        assert {x.strip() for x in rows[0].split(",") if x.strip()} <= {
            "propext", "Classical.choice", "Quot.sound"}, (theorem, rows)
    else:
        assert "'" + theorem + "' does not depend on any axioms" in log, theorem

def read_member(archive, name, output, expected):
    output.parent.mkdir(parents=True, exist_ok=True)
    with archive.open(name) as src, output.open("wb") as dest:
        while chunk := src.read(1024 * 1024):
            dest.write(chunk)
    assert sha(output) == expected, (name, expected)

lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
assert sha(lean) == LEAN_SHA
entries, receipts, revisions = {}, [], set()
base = None
for run_id, artifact_id, digest, revision, subdir, theorem in PINS:
    run = gh_json(f"repos/{REPO}/actions/runs/{run_id}")
    assert run["conclusion"] == "success" and run["head_sha"] == revision
    art = gh_json(f"repos/{REPO}/actions/artifacts/{artifact_id}")
    assert not art["expired"] and art["digest"] == "sha256:" + digest
    assert art["workflow_run"]["id"] == run_id
    archive_path = OUT / (str(artifact_id) + ".zip")
    with archive_path.open("wb") as out:
        subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{artifact_id}/zip"],
                       stdout=out, check=True)
    assert sha(archive_path) == digest
    with zipfile.ZipFile(archive_path) as archive:
        # Both upload recipes place their manifests at the artifact root.
        raw = archive.read("manifest.json")
        manifest = json.loads(raw)
        assert manifest["schema_version"] == 1
        assert manifest["proof_source_revision"] == revision
        assert manifest["lean_binary"]["sha256"] == LEAN_SHA
        assert manifest["claim"]["theorem"] == theorem
        assert manifest["module_count"] == len(manifest["modules"])
        if subdir == "compiled":
            assert json.loads(manifest["claim"]["parent_table"]) == [
                7,24,11,24,14,24,24,16,24,13,24,24]
        audit(archive.read("log" if subdir == "build" else "compile.log").decode(), theorem)
        if base is None:
            base = manifest
        revisions.update(manifest.get("source_revisions", [revision]))
        for row in manifest["modules"]:
            mod = row["module"]
            rel = Path(row["olean_path"])
            assert not rel.is_absolute() and ".." not in rel.parts
            assert rel == Path(mod.replace(".", "/") + ".olean")
            if mod in entries:
                assert row["module_identity_sha256"] == entries[mod]["module_identity_sha256"], (
                    "conflicting exact module identity", mod, artifact_id)
                continue
            read_member(archive, subdir + "/" + rel.as_posix(), BUILD / rel,
                        row["olean_sha256"])
            src = rel.with_suffix(".lean")
            read_member(archive, subdir + "/" + src.as_posix(), BUILD / src,
                        row["source_sha256"])
            entries[mod] = row
        receipts.append(dict(run_id=run_id, artifact_id=artifact_id, sha256=digest,
                             revision=revision, theorem=theorem,
                             manifest_sha256=hashlib.sha256(raw).hexdigest()))
    archive_path.unlink()
    print("Authenticated", artifact_id, len(entries), "merged modules", flush=True)

assert base is not None
merged = dict(base)
merged.update(label="Pinned normalized Raw139 producer union",
              source_revisions=sorted(revisions), modules=list(entries.values()),
              module_count=len(entries),
              claim=dict(theorem=None, parent_table=None, weighted_bound=None))
merged_manifest = OUT / "merged-manifest.json"
merged_manifest.write_text(json.dumps(merged, indent=2))
(OUT / "producer-receipts.json").write_text(json.dumps(receipts, indent=2))
root = "Raw139E1OneRB43Champion" if FULL else "Raw139E1OneRB43"
name = "BB6.Agent3Raw139E1OneRB43." + ("raw139_from_43_at_champion_of_RB" if FULL else "raw139_from_43_smallRB")
cmd = [sys.executable, "tools/lean_compile_closure.py",
       "--workdir", str(BUILD), "--jobs", "2", "--manifest", str(OUT/"manifest.json"),
       "--source-root", str(BUILD), "--precompiled-manifest", str(merged_manifest),
       "--precompiled-dir", str(BUILD), "--label", "Raw139 exact normalized conditional 44 to 43",
       "--theorem", name, "--parent-table", "[7,24,11,24,14,24,24,24,24,24,24,24]" if FULL else "[7,24,11,24,14,24,24,16,24,7,24,24]",
       "--artifact-name", "raw139-normalized43-thin-delta",
       "--provenance-input", str(Path(__file__).resolve())]
for mod in sorted(entries):
    cmd.extend(["--override", f"{mod}={BUILD/(mod.replace('.', '/')+'.lean')}"])
cmd.append(str(P/(root+".lean")))
proc = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(proc.stdout, flush=True)
if proc.returncode:
        raise SystemExit(proc.returncode)
for thm in ["target_is_row", "target_occurs_once", "afterE1RB_count", "raw139_from_43_smallRB"]:
    audit(proc.stdout, "BB6.Agent3Raw139E1OneRB43."+thm)
if FULL:
    audit(proc.stdout, name)
    # The RD source proof is audited in its producer; the final theorem audit
    # above checks its transitive use even when the producer objects are reused.
m = json.loads((OUT/"manifest.json").read_text())
assert m["claim"]["theorem"] == name
assert m["precompiled_core"]["reused_module_count"] > 0
print("SOURCE-ACCEPTED", name, flush=True)
