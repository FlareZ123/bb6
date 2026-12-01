#!/usr/bin/env python3
"""Replay frozen complete E1=1LB subparent discoveries; no new search."""
import json, subprocess, sys, tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
batch=Path(sys.argv[1]).stem
groups=json.loads((root/"lb1_discovery_runs.json").read_text())[batch]
with tempfile.TemporaryDirectory(prefix="raw55-lb1-banks-") as tmp:
    for tag,run_id in groups:
        c=tag[4:]
        parent=f"1RB---_1RC---_0RD{c}_1LD0RE_---1LB_------"
        assert parent in (root.parent/"agent25-raw55/Raw55-open.txt").read_text().splitlines()
        dest=root/(tag.lower()+"_complete.json")
        if dest.exists():
            spec=json.loads(dest.read_text())
        else:
            d=Path(tmp)/tag
            subprocess.run(["gh","run","download",str(run_id),"--repo","FlareZ123/bb6","--name","raw55-lf-discovery","--dir",str(d)],check=True)
            spec=json.loads((d/(tag.lower()+"_discovery.json")).read_text())
        assert spec["move"]=="1LB" and spec["c1"]==c and spec["parent"]==parent
        assert not spec.pop("missing",[]), tag
        assert spec["counts"]["open"]==spec["far"]+sum(len(spec[k]) for k in ("ngrams","recipes","counters","late","lateCycles","bidfa"))
        dest.write_text(json.dumps(spec,sort_keys=True,separators=(",",":"))+"\n")
        print("COMPLETE",tag,spec["counts"]["open"],spec["openSha"],flush=True)
        if dest.stat().st_size<12000:
            print("FROZEN_BANK",tag,dest.read_text().strip(),flush=True)
        subprocess.run([sys.executable,str(root/"generate_siblings.py"),tag],check=True)
