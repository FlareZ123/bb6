#!/usr/bin/env python3
"""Prepare the two Raw46 depth-six candidate partitions.

The original multiparent engine is reused in a disposable checkout; its
tracked config is restored even if discovery fails. No Boolean is accepted
as a proof by this driver.
"""
import argparse, json, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ENGINE = HERE.parent / "agent1-multiparent-cut"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("parent", choices=("raw46_1le", "raw46_1re"))
    ap.add_argument("out", type=Path)
    a = ap.parse_args()
    out = a.out.resolve()
    cfg = json.loads((HERE / "parents-1lere.json").read_text())
    parentfile = ENGINE / "parents.json"
    original = parentfile.read_bytes()
    merged = json.loads(original)
    merged.update(cfg)
    parentfile.write_text(json.dumps(merged, indent=2) + "\n")
    try:
        generated = out / "generated"
        generated.mkdir(parents=True, exist_ok=True)
        if a.parent == "raw46_1le":
            for i in range(4):
                subprocess.run([sys.executable, str(HERE/"generate_late_raw46.py"),
                    "--index", str(i), "--out", str(generated/f"Raw46Late{i}.lean")], check=True)
        subprocess.run([sys.executable, str(ENGINE/"run.py"), a.parent, str(out)], check=True)
        root = generated / (a.parent.title() + ".lean")
        root.write_text(root.read_text().replace("parent_query", "parent_query120000"))
        summary = json.loads((generated/"summary.json").read_text())
        assert summary["frontier_count"] == 0 and summary["frontier_mass"] == 0
        assert summary["parent_cover_emitted"]
        print("Exact complete candidate partition prepared:", root)
    finally:
        parentfile.write_bytes(original)

if __name__ == "__main__":
    main()
