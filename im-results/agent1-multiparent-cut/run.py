#!/usr/bin/env python3
"""Reproduce one parameterized Raw15/Raw26 depth-three cut."""
from __future__ import annotations
import json
import subprocess
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "parents.json").read_text())
def main():
    if len(sys.argv) != 3 or sys.argv[1] not in CONFIG:
        raise SystemExit("usage: run.py raw15|raw26 OUTPUT_DIR")
    name, out = sys.argv[1], Path(sys.argv[2]).resolve()
    cfg = CONFIG[name]
    out.mkdir(parents=True,exist_ok=True)
    binary = out / "discover"
    side = HERE.parent / "agent32-linear-side-cycle"
    subprocess.run(["g++","-std=c++17","-O3","-I",str(side),
        str(HERE/"discover.cpp"),"-o",str(binary)],check=True)
    prefix = out / "root"
    subprocess.run([str(binary),cfg["table"],str(cfg["cut"]),str(cfg["limit"]),
        str(cfg["depth"]),str(prefix)],check=True)
    subprocess.run([sys.executable,str(HERE/"emit.py"),name,str(prefix)+".tsv",
        str(out/"generated")],check=True)
    (out/"run.json").write_text(json.dumps({
        "parent":name,"configuration":cfg,"tsv":str(prefix)+".tsv",
        "open":str(prefix)+".open"
    },indent=2)+"\n")
if __name__ == "__main__":
    main()
