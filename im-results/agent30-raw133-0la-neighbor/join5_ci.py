#!/usr/bin/env python3
"""Check only missing Raw133 siblings, then consume all 24 exact Covers."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
PINS_FILE = HERE / "join5-pins.json"
PINS = json.loads(PINS_FILE.read_text())
GROUPED_MOVES = {"01", "07", "08", "10", "13", "14", "19"}
SPLIT_MOVES = {"07", "08", "10", "19"}
IDS = [f"{i:02}" for i in range(24)]
MISSING = [i for i in IDS if i not in PINS]
ROOT = "1RB0LF1RC---0RD---1LE---0LA------1LA"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def run(*cmd, **kw):
    return subprocess.run([str(x) for x in cmd], cwd=REPO, check=True, **kw)

def root_module(move):
    return {"08": "Raw133A30A5Batch2", "10": "Raw133A30A5Batch3",
            "18": "Raw133A30Bounded4", "21": "Raw133A30A5Batch4"}.get(
                move, "Raw133A30A5Branch" + move)

def bundle(directory):
    p = Path(directory)
    manifest = p / "manifest.json"
    assert manifest.is_file(), f"missing manifest: {manifest}"
    return manifest, p / "compiled" if (p / "compiled").is_dir() else p

def assert_root(directory, module):
    manifest, _ = bundle(directory)
    data = json.loads(manifest.read_text())
    assert module in {x["module"] for x in data["roots"]}, (directory, module)
    assert module in {x["module"] for x in data["modules"]}, (directory, module)
    return data

def fetch_pin(key, target):
    run_id, artifact, digest, module, *job_ids = PINS[key]
    target.mkdir(parents=True, exist_ok=True)
    gh_repo = os.environ["GITHUB_REPOSITORY"]
    def api_json(path):
        return json.loads(run("gh", "api", f"repos/{gh_repo}/{path}",
                              stdout=subprocess.PIPE).stdout)
    receipt = api_json(f"actions/runs/{run_id}")
    if job_ids:
        job = api_json(f"actions/jobs/{job_ids[0]}")
        assert job["run_id"] == run_id and job["conclusion"] == "success", job
    else:
        assert receipt["conclusion"] == "success", (run_id, receipt["conclusion"])
    meta = api_json(f"actions/artifacts/{artifact}")
    assert not meta["expired"], artifact
    assert meta["digest"] == "sha256:" + digest, (artifact, meta.get("digest"))
    assert meta["workflow_run"]["id"] == run_id, (artifact, run_id)
    archive = target.parent / f"raw133-{key}-{artifact}.zip"
    with archive.open("wb") as out:
        run("gh", "api", f"repos/{gh_repo}/actions/artifacts/{artifact}/zip", stdout=out)
    with archive.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == digest, artifact
    with zipfile.ZipFile(archive) as z:
        for entry in z.infolist():
            p = Path(entry.filename)
            assert not p.is_absolute() and ".." not in p.parts, entry.filename
        z.extractall(target)
    archive.unlink()
    assert_root(target, module)
    print(f"ACCEPTED INPUT {key}: run={run_id}, artifact={artifact}, root={module}", flush=True)

def prepare(move):
    assert move in IDS and move != "18"
    dest = HERE / ("generated-ancestor5-" + move)
    recipe = HERE / "ancestor5-recipes" / (move + ".json")
    if move in GROUPED_MOVES:
        run("node", HERE / "replay_grouped.cjs", "a5", int(move), dest, 240 if move in SPLIT_MOVES else 0)
    else:
        run("node", HERE / "ancestor5.cjs", int(move), dest, recipe)
    produced = dest / ("Raw133A30A5Branch" + move + ".lean")
    committed = HERE / produced.name
    assert produced.read_bytes() == committed.read_bytes(), ("root mismatch", move)
    produced.unlink()
    data = json.loads((dest / "recipe.json").read_text())
    i = int(move)
    action = str(int(i >= 12)) + ("R" if i % 12 >= 6 else "L") + chr(65 + i % 6)
    expected = ROOT[:9] + action + ROOT[12:]
    assert data["child"] == expected, (move, data["child"], expected)
    assert len(data["residual"]) == {"08": 2, "10": 1, "21": 2}.get(move, 0), move
    return dest, recipe

def audit(log, names):
    pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log.read_text())
    for name in names:
        axioms = [set(a.strip() for a in raw.split(",") if a.strip())
                  for n, raw in pairs if n == name]
        assert axioms and all(a <= ALLOWED for a in axioms), (name, axioms)
        print(f"LEAN AXIOMS {name}: {sorted(axioms[0])}", flush=True)

def compile_root(module, out, source_dirs, provenance, theorem, precompiled, jobs=4):
    out.mkdir(parents=True, exist_ok=True)
    manifest, objects = precompiled
    cmd = ["python3", "tools/lean_compile_closure.py", HERE / (module + ".lean"),
           "--workdir", out / "compiled", "--manifest", out / "manifest.json",
           "--precompiled-manifest", manifest, "--precompiled-dir", objects,
           "--jobs", jobs, "--theorem", theorem]
    for path in source_dirs:
        cmd.extend(["--source-root", path])
    for path in provenance:
        cmd.extend(["--provenance-input", path])
    log = out / "compile.log"
    with log.open("w") as stream:
        p = subprocess.Popen([str(x) for x in cmd], cwd=REPO,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for line in p.stdout:
            print(line, end="", flush=True)
            stream.write(line)
        if p.wait():
            raise SystemExit(p.returncode)
    audit(log, [theorem])
    return assert_root(out, module)

def branch(move, out, prior):
    assert move in MISSING, ("not an unaccepted branch", move)
    fetch_pin("xor" if move in ("08", "10") else "00", prior)
    source, recipe = prepare(move)
    theorem = f"BB6.Agent30Raw133A5X{move}.child_cover"
    compile_root(root_module(move), out, [source],
                 [recipe, HERE / "ancestor5.cjs", HERE / "discover.cjs",
                  HERE / "emit_ancestor.cjs", PINS_FILE],
                 theorem, bundle(prior))

def join(new, merged, out):
    sources = []
    provenance = [PINS_FILE, HERE / "ancestor5.cjs", HERE / "discover.cjs",
                  HERE / "emit_ancestor.cjs", HERE / "grouped_far.cjs", HERE / "replay_grouped.cjs", Path(__file__)]
    intake = new.parent / "all-children"
    intake.mkdir(parents=True, exist_ok=True)
    for move in IDS:
        dst = intake / move
        if move in PINS:
            fetch_pin(move, dst)
        else:
            src = new / ("h272-raw133-5child-" + move)
            assert_root(src, root_module(move))
            src.rename(dst)
        assert_root(dst, root_module(move))
    for move in IDS:
        if move != "18":
            source, recipe = prepare(move)
            sources.append(source)
            provenance.append(recipe)
    run("python3", "im-results/agent30-h272-compressed-certificate/generate_rank_cut_shards.py")
    run("node", HERE / "emit_ancestor.cjs", "4")
    sources.append(HERE / "generated-ancestor4")
    run("python3", "tools/merge_lean_closure_manifests.py", intake,
        "--expected-manifests", 24, "--output-dir", merged / "compiled",
        "--manifest", merged / "manifest.json")
    theorem = "BB6.Agent10Raw133Join5.five_hole_cover"
    data = compile_root("Agent10Raw133Join5", out, sources, provenance,
                        theorem, bundle(merged), jobs=2)
    reused = set(data["precompiled_core"]["reused_modules"])
    expected = {root_module(i) for i in IDS}
    assert expected <= reused, ("unconsumed child objects", sorted(expected - reused))
    audit(out / "compile.log", ["BB6.Agent10Raw133Join5.children", theorem])
    print("ALL 24 EXACT CHILD COVERS CONSUMED; 25^5 = 9765625 labelled completions", flush=True)

if __name__ == "__main__":
    if sys.argv[1] == "branch":
        branch(sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4]))
    elif sys.argv[1] == "join":
        join(*(Path(x) for x in sys.argv[2:]))
    else:
        raise SystemExit("use branch MOVE OUT PRIOR or join NEW MERGED OUT")
