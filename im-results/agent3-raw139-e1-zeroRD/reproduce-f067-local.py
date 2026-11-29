#!/usr/bin/env python3
"""Compile the exact locally accepted F067 closure from two Actions ZIPs.

Artifact 15304095925 is the source bundle; artifact 15282094751 is ordinary
shard 0. The corrected F067RayStart.lean is pinned by its SHA-256.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import zipfile

SOURCE_ZIP = "51908aabdf9a2dcf970850178aad85fe6574d130393559a388d8109f1f3dfec2"
ORDINARY_ZIP = "f4823063af149b6777143f8548401b231834d07c7087c82857e52e7fc5b02968"
LEAN_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
START_SHA = "cc15024dcfee9350e73bea1c980594b41107dff0fe8c3083e7ba6ba9ab1cb2c4"
THEOREMS = ("f067_native_halt", "f067_weighted_cover", "f067_attained", "f067_champion_cover")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(path, digest):
    if sha(path) != digest:
        raise ValueError(f"SHA256 mismatch: {path}")
    return path


def main():
    p = argparse.ArgumentParser()
    p.add_argument("source_zip", type=Path)
    p.add_argument("ordinary_zip", type=Path)
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--start", type=Path, default=Path(__file__).with_name("F067RayStart.lean"))
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    out = a.output.resolve()
    lean = check(a.lean.resolve(), LEAN_SHA)
    out.mkdir(parents=True, exist_ok=False)
    with zipfile.ZipFile(check(a.source_zip, SOURCE_ZIP)) as z:
        z.extractall(out / "source")
    with zipfile.ZipFile(check(a.ordinary_zip, ORDINARY_ZIP)) as z:
        z.extractall(out / "ordinary")
    src, obj = out / "source/sources", out / "compiled"
    obj.mkdir()
    sm = json.loads((out / "source/source-manifest.json").read_text())
    assert sm["revision"] == "01ca3e8488bbfe86d8dbb2f7b81363661a7fd72e"
    modules = sm["modules"]
    ordinary = json.loads((out / "ordinary/manifest.json").read_text())
    assert ordinary["lean_binary"]["sha256"] == LEAN_SHA
    old = {m["module"]: m for m in ordinary["modules"]}
    order = []
    def visit(k):
        if k in order:
            return
        for dep in modules[k]["imports"]:
            if dep in modules:
                visit(dep)
        order.append(k)
    visit("F067RayComplete")
    for k in order:
        check(src / (k + ".lean"), modules[k]["sha256"])
    shutil.copyfile(check(a.start, START_SHA), src / "F067RayStart.lean")
    modules["F067RayStart"]["sha256"] = START_SHA
    env = dict(os.environ, LEAN_PATH=str(obj))
    reused, result = set(), {}
    for k in order:
        m = modules[k]
        f, target = src / (k + ".lean"), obj / (k + ".olean")
        deps = [d for d in m["imports"] if d in modules]
        if (k in old and old[k]["source_sha256"] == m["sha256"]
                and old[k]["project_imports"] == deps
                and all(d in reused for d in deps)):
            shutil.copyfile(check(out / "ordinary/compiled" / (k + ".olean"),
                                  old[k]["olean_sha256"]), target)
            reused.add(k)
        else:
            print("COMPILE", k, flush=True)
            subprocess.run([str(lean), "-o", str(target), str(f)], cwd=src, env=env, check=True)
        result[k] = dict(source_sha256=sha(f), olean_sha256=sha(target),
                         imports=deps, reused=k in reused)
    assert len(order) == 97 and len(reused) == 50
    audit = src / "F067Audit.lean"
    audit.write_text("import F067RayComplete\n" + "".join(
        f"#print axioms BB6.Agent3F067.{t}\n" for t in THEOREMS))
    proc = subprocess.run([str(lean), str(audit)], cwd=src, env=env,
                          check=True, capture_output=True, text=True)
    print(proc.stdout, end="")
    for t in THEOREMS:
        full = "BB6.Agent3F067." + t
        rows = re.findall(re.escape("'" + full + "' depends on axioms: [") + r"([^\]]*)\]", proc.stdout)
        if len(rows) != 1 or {x.strip() for x in rows[0].split(",")} != STANDARD:
            raise ValueError(f"unexpected axiom audit: {full}")
    (out / "local-manifest.json").write_text(json.dumps({
        "source_artifact": 15304095925, "ordinary_artifact": 15282094751,
        "source_revision": sm["revision"], "startup_source_sha256": START_SHA,
        "lean_sha256": LEAN_SHA, "modules": result,
        "axiom_audit": proc.stdout}, indent=2) + "\n")
    print(f"ACCEPTED: {len(order)} modules, {len(reused)} reused; four standard-axiom theorems")


if __name__ == "__main__":
    main()
