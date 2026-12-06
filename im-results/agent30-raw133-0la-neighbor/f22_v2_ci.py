#!/usr/bin/env python3
"""Receive the exact F22 conditional cut and 17 independent Cover roots."""
import json,sys,hashlib
from pathlib import Path
import join5_ci as base
import grouped_ci as g
HERE=Path(__file__).resolve().parent
PINS=HERE/"f22-v2-pins.json"
def main(inputs,merged,out,run,artifact,digest):
    pins=json.loads(PINS.read_text())
    pins["conditional"]=[int(run),int(artifact),digest,"Agent10Raw133F22"]
    base.PINS.update(pins)
    for key in pins:
        base.fetch_pin(key,inputs/key)
    sources=[]
    for key in pins:
        manifest,objects=base.bundle(inputs/key)
        for e in json.loads(manifest.read_text())["modules"]:
            path=objects/(e["module"].replace(".","/")+".lean")
            assert path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest()==e["source_sha256"],(key,e["module"])
        sources.append(objects)
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,
             "--expected-manifests",len(pins),"--hardlink",
             "--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    ns="BB6.Agent10Raw133F22V2."
    data=g.compile_sources([HERE/"Agent10Raw133F22V2.lean"],out,sources,base.bundle(merged),
        [PINS,Path(__file__)],[ns+x for x in ["outstanding_count","frontier_partition","frontier_reverse","solved_cover","cover_of_remaining"]],jobs=2)
    assert {v[3] for v in pins.values()}<=set(data["precompiled_core"]["reused_modules"])
    print("F22 V2: 17 accepted literal Covers received; 9 exact outstanding tables",flush=True)
if __name__=="__main__":
    main(*(Path(x) for x in sys.argv[1:4]),*sys.argv[4:])
