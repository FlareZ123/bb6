#!/usr/bin/env python3
"""Regenerate all seven literal C1 representative proof families under disjoint module names.

The original independently accepted proof generators share Raw44Cut module
and declaration names. Rename generated modules and their references as a
unit before compiling the final exact-table adapter. No proof term or
certificate is changed other than systematic identifier renaming.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EMITTER = ROOT / "im-results/agent19-raw40-cut/emit_autopump.py"
OLD = ("0LA", "0LE", "0RA", "0RE", "1RA")
NEW = ("1LE", "1RE")

def run(*args, **kwargs):
    subprocess.run(args, cwd=ROOT, check=True, **kwargs)

def rename_modules(directory, branch):
    prefix = "Raw44Old" + branch
    originals = sorted(directory.glob("Raw44Cut*.lean"))
    assert originals, (directory, "no generated proof modules")
    for source in originals:
        target = directory / source.name.replace("Raw44Cut", prefix)
        target.write_text(source.read_text().replace("Raw44Cut", prefix))
        source.unlink()
    if branch == "1RA":
        source = directory / "Raw44C1RAClosed.lean"
        target = directory / "Raw44Old1RAClosed.lean"
        target.write_text(source.read_text().replace("Raw44Cut", prefix).replace(
            "Agent8Raw44C1RAClosed", "Agent8Raw44Old1RAClosed"))
        source.unlink()

def generate(output, branch):
    if branch in NEW:
        run(sys.executable, str(HERE / "generate_remaining_c1.py"), str(output), "--branch", branch)
        return output / ("generated-" + branch)
    directory = output / ("generated-" + branch)
    directory.mkdir(parents=True, exist_ok=True)
    if branch == "0LE":
        # Recompute the existing digest-pinned witness set; the generated
        # AutoPump module is kept outside the checkout.
        run(sys.executable, str(HERE / "prepare_0le_autopump.py"))
        with (directory / "Raw44C1LEAutoPump.lean").open("w") as stream:
            run(sys.executable, str(EMITTER), str(HERE / "0LE-autopump-certs.jsonl"),
                "BB6.Agent16Raw44.C1LE", stdout=stream)
    if branch == "1RA":
        run("node", str(HERE / "generate_cut_c1ra_conditional.cjs"), str(directory), "128")
        run("node", str(ROOT / "im-results/agent8-raw44/emit_c1ra_closed.cjs"), str(directory))
    else:
        run("node", str(HERE / "generate_cut.cjs"), str(directory), "128", branch)
    rename_modules(directory, branch)
    return directory

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--branch", choices=OLD+NEW)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    branches = (args.branch,) if args.branch else OLD+NEW
    for branch in branches:
        directory = generate(output, branch)
        files = sorted(directory.glob("*.lean"))
        assert files
        assert not any(p.name.startswith("Raw44Cut") for p in files)
        print(branch, len(files), "modules", flush=True)
        # A manifest gives the exact generated source identity for each shard.
        (directory / "source-sha256.txt").write_text("".join(
            f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n" for p in files))

if __name__ == "__main__":
    main()
