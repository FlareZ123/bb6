#!/usr/bin/env python3
"""Consume the accepted 11-residual frontier without rebuilding the canonical cut."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile

ROOT = Path(__file__).resolve().parents[3]
H = Path(__file__).resolve().parent
ARTIFACTS = {
    "partial": (15302743857, "c41c507368ca69f0958ca4d16c160806090e9bd1f883ed52cb587969cfc04244"),
    "late": (15305257487, "032dcdf484863d8183fcdd4d907cc7ef9b5724544f934c9866dff177dceda5da"),
    "23011": (15242367964, "83c97698c7fa70b651cf1b84f1fc3f5e7fcc6f2c34e1d4dc8d561398028f9b0d"),
    "stutter": (15297793101, "50e4def2cc0bcb763397837867972a683dec535a2cb6d3f83f4aeac5bd5218be"),
    "motif": (15248864844, "46eb5d69b78a1ff9ce8ea27b974bdb4db22c5f4d4bba148e6d3cda7f43fcc1f5"),
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def add(dst, name, data):
    p = dst / name
    if p.exists():
        assert p.read_bytes() == data, f"conflicting artifact member {name}"
    else:
        p.write_bytes(data)

def run(args, **kw):
    print("+", " ".join(map(str, args[:8])), flush=True)
    subprocess.run(list(map(str, args)), check=True, **kw)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("work", type=Path)
    parser.add_argument("--zips", type=Path, help="offline raw56-NAME.zip inputs")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    union = work / "union"
    union.mkdir(exist_ok=True)
    assert not list(union.iterdir()), "use a fresh output directory"
    zips = args.zips or work
    manifests = []
    for name, (aid, digest) in ARTIFACTS.items():
        archive = zips / f"raw56-{name}.zip"
        if not archive.exists():
            assert args.zips is None, archive
            with archive.open("wb") as f:
                run(["gh", "api", f"/repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{aid}/zip"], stdout=f)
        assert sha(archive.read_bytes()) == digest, (name, aid)
        with zipfile.ZipFile(archive) as z:
            for info in z.infolist():
                base = Path(info.filename).name
                if base.endswith((".lean", ".olean")):
                    add(union, base, z.read(info))
                elif base == "manifest.json":
                    out = work / f"{name}-manifest.json"
                    assert not out.exists(), (name, base)
                    out.write_bytes(z.read(info))
                    manifests.append(out)
        print("accepted artifact", name, aid, digest, flush=True)
    # The two early witness exports contain the FastBiDFA object but omit its source.
    fast = ROOT / "im-results/agent32-raw59/FastBiDFA.lean"
    assert subprocess.check_output(["git", "hash-object", str(fast)], cwd=ROOT, text=True).strip() == "6d31e7e2f081eac524a9c7bb8bd33e55bc1dfd7f"
    add(union, fast.name, fast.read_bytes())
    # Check the already accepted objects against their exact manifest records.
    for manifest in manifests:
        for e in json.loads(manifest.read_text())["modules"]:
            mod = e["module"]
            assert sha((union / f"{mod}.lean").read_bytes()) == e["source_sha256"], mod
            assert sha((union / f"{mod}.olean").read_bytes()) == e["olean_sha256"], mod
    # Reconstruct the four previously checked all-time leaf proofs.
    for i, digest in {
        22924: "46da8468a182fdeae0a57d41b69afba3fd2b68e3c147446a625c5c9b761191c6",
        22928: "a595cf1fee2a03087238a08a506e6afca62efb5bf33159c75a1de32a8f8bab70",
        22935: "469d77a26f2105115e725556237097e5d801398af0548490ec56e9e350b13c25",
    }.items():
        mod = f"Raw56LE{i}.lean"
        data = gzip.decompress(base64.b64decode((H / (mod + ".gz.b64")).read_bytes()))
        assert sha(data) == digest, mod
        add(union, mod, data)
    run(["python", ROOT / "im-results/agent4-raw56-22925/unpack_22925.py", union])
    for p in [
        H / "Raw56LE22934.lean", H / "Raw56LE22923.lean",
        ROOT / "im-results/agent4-raw56-1rf/Raw56LE23040.lean",
        ROOT / "im-results/agent4-raw56-1rf/Raw56LE24607.lean",
        H / "Raw56LE1RCBank.lean", H / "Raw56LE1RCFull.lean",
    ]:
        add(union, p.name, p.read_bytes())
    env = dict(os.environ, LEAN_PATH=str(union))
    log = work / "compile.log"
    with log.open("w") as f:
        for mod in [
            "Raw56LE22924", "Raw56LE22928", "Raw56LE22935",
            "Raw56LE22925Grammar", "Raw56LE22925", "Raw56LE22934",
            "Raw56LE22923", "Raw56LE23040", "Raw56LE24607",
            "Raw56LE1RCBank", "Raw56LE1RCFull",
        ]:
            print("kernel-checking", mod, flush=True)
            result = subprocess.run(
                ["lean", "-o", mod + ".olean", mod + ".lean"],
                cwd=union, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            print(result.stdout, end="", flush=True)
            f.write(result.stdout)
            f.flush()
            result.check_returncode()
    run(["python", ROOT / "im-results/agent1-raw57/check_axioms.py", log,
         "--require", "BB6.Agent11Raw56.LE1RCFull.checked",
         "--require", "BB6.Agent11Raw56.LE1RCFull.all_quotient",
         "--require", "BB6.Agent11Raw56.LE1RCFull.cover"])
    assert "sorryAx" not in log.read_text() and "native_decide" not in log.read_text()
    # Recompute exact import identities for the complete source dependency cone.
    cmd = ["python", ROOT / "tools/lean_compile_closure.py",
           "--manifest-only", "--artifact-dir", union, "--source-root", union,
           "--manifest", union / "manifest.json", "--label", "raw56-le1rc-complete-thin",
           "--theorem", "BB6.Agent11Raw56.LE1RCFull.cover",
           "--weighted-bound", "1000000",
           "--parent-table", "1RB---_1RC---_0RD---_1LD1LE_1RC0LE_------",
           "--artifact-name", "raw56-le1rc-complete-source-accepted"]
    for p in sorted(union.glob("*.lean")):
        cmd += ["--override", f"{p.stem}={p}"]
    for p in manifests:
        cmd += ["--compare-manifest", p]
    for p in [Path(__file__), H / "Raw56LE1RCBank.lean", H / "Raw56LE1RCFull.lean"]:
        cmd += ["--provenance-input", p]
    cmd += [union / "Raw56LE1RCFull.lean"]
    run(cmd, cwd=ROOT)
    # Keep only the actual dependency cone; preserve all original source bytes.
    manifest = json.loads((union / "manifest.json").read_text())
    keep = {m["module"] + ext for m in manifest["modules"] for ext in (".lean", ".olean")}
    for p in union.iterdir():
        if p.suffix in (".lean", ".olean") and p.name not in keep:
            p.unlink()
    shutil.copy2(log, union / "compile.log")
    (union / "accepted-inputs.json").write_text(json.dumps(ARTIFACTS, indent=2) + "\n")
    print("complete source closure:", len(manifest["modules"]), flush=True)

if __name__ == "__main__":
    main()
