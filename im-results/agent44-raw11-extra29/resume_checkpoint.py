#!/usr/bin/env python3
"""Finish the exact cancelled Extra29 source closure from its trusted CI artifact.

Run: python resume_checkpoint.py extracted-artifact-dir /path/to/lean
No generator, discovery search, or theorem changes are performed.
"""
from pathlib import Path
import os
import re
import subprocess
import sys

root = Path(sys.argv[1]).resolve() / "raw11-certified"
generated = root.parent / "raw11-generated"
lean = str(Path(sys.argv[2]).resolve())
version = subprocess.check_output([lean, "--version"], text=True)
if "4.36.0-rc2" not in version or "b35cb10" not in version:
    raise SystemExit("expected pinned Lean 4.36.0-rc2 b35cb10")
for p in generated.glob("*.lean"):
    if p.read_bytes() != (root / p.name).read_bytes():
        raise SystemExit(f"source mismatch: {p.name}")
sources = {p.stem: p for p in root.glob("*.lean")}
if len(sources) != 149:
    raise SystemExit("unexpected frozen source-closure census")
deps = {n: set(re.findall(r"^import\s+(\S+)", p.read_text(), re.M))
        for n, p in sources.items()}
env = {**os.environ, "LEAN_PATH": str(root)}
while True:
    missing = {n for n, p in sources.items() if not p.with_suffix(".olean").is_file()}
    if not missing:
        break
    ready = sorted((n for n in missing if not deps[n] & missing),
                   key=lambda n: sources[n].stat().st_size)
    if not ready:
        raise SystemExit(f"blocked dependency closure: {sorted(missing)}")
    n = ready[0]
    p = sources[n]
    tmp = p.with_suffix(".tmp.olean")
    tmp.unlink(missing_ok=True)
    print(f"Compiling {n}", flush=True)
    subprocess.run([lean, "-o", tmp.name, p.name], cwd=root, env=env, check=True)
    tmp.replace(p.with_suffix(".olean"))
audit = root.parent / "Extra29Audit.lean"
audit.write_text("import Agent5Raw11Extra29\n#print axioms BB6.Agent5Raw11Extra29.cover\n")
out = subprocess.check_output([lean, str(audit)], cwd=root, env=env, text=True)
print(out, end="")
if "'BB6.Agent5Raw11Extra29.cover' depends on axioms: [propext, Classical.choice, Quot.sound]" not in out:
    raise SystemExit("unexpected transitive axiom profile")
