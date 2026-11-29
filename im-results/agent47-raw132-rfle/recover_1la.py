#!/usr/bin/env python3
"""Restore the exact 182 sources already kernel-checked in run 46244870851."""
import hashlib
import pathlib
import re
import sys
import zipfile

ARTIFACT_SHA = "c0ac496035ce6f85b0f0986897c9cd97aa32996df2e4d13404ce1c2d78f96f2d"
MANIFEST_SHA = "c2ad351dcc78a34abf56ecbbdb99f6f889eeaf18f474ecfa418cb5a0279f9fb4"
WORK = "home/runner/work/_temp/raw132-rfle-1la/"
SOURCE = "home/runner/work/bb6/bb6/im-results/agent20-raw132/proof1LA/"
TARGET = pathlib.Path("im-results/agent20-raw132/proof1LA")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def recover(artifact: pathlib.Path) -> None:
    with artifact.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").hexdigest() != ARTIFACT_SHA:
            raise ValueError("unexpected Raw132 1LA artifact ZIP digest")
    with zipfile.ZipFile(artifact) as z:
        manifest = z.read(WORK + "proof1LA-sources.sha256")
        if digest(manifest) != MANIFEST_SHA:
            raise ValueError("unexpected checked source manifest digest")
        audit = z.read(WORK + "Raw132RFLELA.axioms.log").decode()
        name = "BB6.Agent20Raw132RFLELA.cover"
        expected_type = (name + " (m : BB6Coverage.Machine) (hm : "
                         "BB6Coverage.compatible BB6.Agent20Raw132RFLELA.parent m) :\n"
                         "  BB6.Agent13BlankDelay.WeightedBound 3000 m")
        if expected_type not in audit:
            raise ValueError("missing exact Cover theorem type")
        report = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", audit)
        if report is None or set(report.group(1).split(", ")) != {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError("unexpected theorem axiom audit")
        sources = {}
        for line in manifest.decode().splitlines():
            sha, path = line.split("  ", 1)
            if not path.startswith("/" + SOURCE):
                raise ValueError("unexpected source manifest path")
            filename = path[len(SOURCE) + 1:]
            if not re.fullmatch(r"Raw132RFLELA[A-Za-z0-9_]+\.lean", filename) or filename in sources:
                raise ValueError("unexpected or duplicate module name")
            data = z.read(SOURCE + filename)
            if digest(data) != sha:
                raise ValueError(f"source digest mismatch: {filename}")
            if z.read(WORK + "tools/proof1LA/" + filename) != data:
                raise ValueError(f"checked source copy differs: {filename}")
            sources[filename] = data
        actual = {p[len(SOURCE):] for p in z.namelist() if p.startswith(SOURCE) and p.endswith(".lean")}
        if len(sources) != 182 or set(sources) != actual or "Raw132RFLELARoot.lean" not in sources:
            raise ValueError("incomplete or extra generated Lean source inventory")
    if TARGET.exists():
        extras = {p.name for p in TARGET.glob("*.lean")} - set(sources)
        if extras:
            raise ValueError(f"unexpected existing Lean sources: {sorted(extras)}")
    for filename, data in sources.items():
        dest = TARGET / filename
        if dest.exists() and dest.read_bytes() != data:
            raise ValueError(f"refusing to overwrite differing source: {dest}")
    TARGET.mkdir(parents=True, exist_ok=True)
    for filename, data in sources.items():
        (TARGET / filename).write_bytes(data)
    print(audit, end="")
    print(f"Recovered {len(sources)} exact source modules from artifact 15303569321.")


if __name__ == "__main__":
    recover(pathlib.Path(sys.argv[1]))
