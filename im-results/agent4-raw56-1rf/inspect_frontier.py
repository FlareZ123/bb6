#!/usr/bin/env python3
"""Reconstruct and extract exact Raw56 E1=0LE open-table rows for 1RC/1RF triage.

This is an inventory tool, not a proof. It compiles the pinned canonical cut
program and authenticates the complete 26,493-row open list before extracting
the selected frozen indices.
"""
from pathlib import Path
import base64
import gzip
import hashlib
import itertools
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CUT = ROOT / "im-results/agent7-raw49/cut.cpp"
CUT_GIT_BLOB_SHA1 = "88d5dfc4994f8bd203fe3f3def5ea90efda86037"
PARENT = "1RB---_1RC---_0RD---_1LD1LE_---0LE_------"
OPEN_SHA256 = "aba63f28439c707c3343fd4ff53f66717d5924b88b1aa8012947f6039e0da7ef"
INVENTORY = ROOT / "im-results/agent1-raw56/le/inventory-79.json.gz.b64"
INVENTORY_SHA256 = "869a651cebab0b5eda351eb783438e7040237b3412747f3ac6265629b840da6f"
COUNT = 26493
IDS = list(range(22923, 22937)) + [23828]


def main() -> None:
    out = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path("/tmp/raw56-1rf-triage")
    out.mkdir(parents=True, exist_ok=True)
    raw_cut = CUT.read_bytes()
    got_cut = hashlib.sha1(b"blob " + str(len(raw_cut)).encode() + b"\0" + raw_cut).hexdigest()
    if got_cut != CUT_GIT_BLOB_SHA1:
        raise SystemExit(f"cut.cpp Git blob SHA-1 mismatch: {got_cut}")
    exe = out / "cut"
    subprocess.run(["g++", "-std=c++20", "-O3", str(CUT), "-o", str(exe)], check=True)
    prefix = out / "global-le"
    subprocess.run([str(exe), PARENT, "1000", "32", "7", str(prefix)], check=True)
    opened = prefix.with_suffix(".open")
    digest = hashlib.sha256(opened.read_bytes()).hexdigest()
    if digest != OPEN_SHA256:
        raise SystemExit(f"canonical open-list SHA256 mismatch: {digest}")
    rows = opened.read_text().splitlines()
    if len(rows) != COUNT:
        raise SystemExit(f"expected {COUNT} open rows, found {len(rows)}")
    if any(i < 0 or i >= len(rows) for i in IDS):
        raise SystemExit("selected frozen index outside canonical open list")

    raw_inventory = gzip.decompress(base64.b64decode(INVENTORY.read_text()))
    inventory_digest = hashlib.sha256(raw_inventory).hexdigest()
    if inventory_digest != INVENTORY_SHA256:
        raise SystemExit(f"inventory SHA256 mismatch: {inventory_digest}")
    inv = json.loads(raw_inventory)
    hard = set(inv["remaining"])
    late = {r[0]: r for r in inv["late"]}
    extra = {i: code for code, ds in inv["fmore"] for i in itertools.accumulate(ds)}
    abstract = {i: params for params, ds in inv["abs"] for i in itertools.accumulate(ds)}
    sat = {r[0] for r in inv["sat"]}

    def classification(i: int) -> str:
        labels = []
        if i in hard:
            labels.append("hard residual")
        if i in late:
            labels.append("late " + str(late[i]))
        if i in extra:
            labels.append("extra FAR")
        if i in abstract:
            labels.append("finite abstraction")
        if i in sat:
            labels.append("SAT")
        return ", ".join(labels) if labels else "other / base FAR"

    lines = [
        "# Exact Raw56 E1=0LE inventory rows for 1RC/1RF follow-up",
        "",
        "**Status:** deterministic inventory extraction only; no halting or nonhalting claim.",
        "",
        f"- Canonical parent: `{PARENT}`",
        f"- Open rows: {COUNT}",
        f"- Open-list SHA-256: `{digest}`",
        f"- Pinned cut.cpp Git blob SHA-1: `{got_cut}`",
        f"- Frozen inventory SHA-256: `{inventory_digest}`",
        "- Extracted frozen indices: " + ", ".join(map(str, IDS)),
        "",
        "| Frozen index | Exact partial table | B1 slot | E0/E1 slot | Inventory classification |",
        "|---:|---|---|---|---|",
    ]
    for i in IDS:
        table = rows[i]
        fields = table.split("_")
        if len(fields) != 6:
            raise SystemExit(f"malformed table at {i}: {table}")
        lines.append(f"| {i} | `{table}` | `{fields[1][3:]}` | `{fields[4]}` | {classification(i)} |")
    text = "\n".join(lines) + "\n"
    (out / "triage.md").write_text(text)
    print(f"OPEN_SHA256 {digest}")
    print(f"INVENTORY_SHA256 {inventory_digest}")
    print("HARD_RESIDUALS", sorted(i for i in IDS if i in hard))
    for i in IDS:
        print(f"{i} {rows[i]}")
    print(f"TRIAGE_FILE {out / 'triage.md'}")


if __name__ == "__main__":
    main()
