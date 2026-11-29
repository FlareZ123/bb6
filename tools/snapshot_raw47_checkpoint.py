#!/usr/bin/env python3
"""Export only the authenticated prefix of an interrupted Raw47 replay.

This is recovery data, not a proof. The existing resume path still checks the
full plan, all stage hashes, source identity and final theorem/axioms.
"""
import hashlib
import json
from pathlib import Path
import shutil
import sys


def snapshot(source: Path, output: Path) -> None:
    report_path = source / "report.json"
    if not report_path.is_file():
        print("No Raw47 replay report to checkpoint")
        return
    report = json.loads(report_path.read_text())
    chunks = report.get("chunks", [])
    if not chunks:
        print("No completed Raw47 replay chunks")
        return
    if report.get("prefix") != "A50Raw47Slice":
        raise ValueError("Unexpected replay prefix")
    files = []
    for index, chunk in enumerate(chunks):
        stage = f"A50Raw47SliceChunk{index:04d}"
        if chunk["stage"] != stage:
            raise ValueError(f"Noncontiguous replay prefix: {stage}")
        obj = source / "objects" / (stage + ".olean")
        with obj.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest != chunk["olean_sha256"]:
            raise ValueError(f"Replay object hash mismatch: {stage}")
        files.append(obj)
    if report["staged_root"] != chunks[-1]["stage"]:
        raise ValueError("Replay report root disagrees with completed prefix")
    objects = output / "objects"
    objects.mkdir(parents=True, exist_ok=False)
    for obj in files:
        shutil.copy2(obj, objects / obj.name)
    # Publish the manifest last. Ignore any unreported in-flight stage object.
    shutil.copy2(report_path, output / "report.json")
    print(f"Checkpoint ready: {len(files)} completed Raw47 chunks")


if __name__ == "__main__":
    snapshot(Path(sys.argv[1]), Path(sys.argv[2]))
