#!/usr/bin/env python3
"""Join only source-accepted exact conditional sibling and leaf closures."""
import json, sys, hashlib
from pathlib import Path
import join5_ci as base
import grouped_ci as g
HERE=Path(__file__).resolve().parent

def main(family,inputs,merged,out):
    assert family in ("f14","f16")
    pinsfile=HERE/(family+"-close-pins.json")
    pins=json.loads(pinsfile.read_text())
    base.PINS.update(pins)
    sources=[]
    for key in pins:
        base.fetch_pin(key,inputs/key)
        manifest,objects=base.bundle(inputs/key)
        data=json.loads(manifest.read_text())
        for entry in data["modules"]:
            path=objects/(entry["module"].replace(".","/")+".lean")
            assert path.is_file(), (key,entry["module"])
            assert hashlib.sha256(path.read_bytes()).hexdigest()==entry["source_sha256"]
        sources.append(objects)
    base.run("python3","tools/merge_lean_closure_manifests.py",inputs,
             "--expected-manifests",len(pins),"--hardlink",
             "--output-dir",merged/"compiled","--manifest",merged/"manifest.json")
    tag=family.upper()
    root=HERE/(tag+"Closed.lean")
    ns="BB6.Agent30Raw133"+tag+"Closed."
    data=g.compile_sources([root],out,sources,base.bundle(merged),
                           [pinsfile,Path(__file__),root],
                           [ns+x for x in ("exact_last","fine_discharge","cover")],jobs=2)
    assert {pin[3] for pin in pins.values()}<=set(data["precompiled_core"]["reused_modules"])
    print("ACCEPTED unconditional exact "+tag+" five-hole parent Cover",flush=True)
if __name__=="__main__":
    main(sys.argv[1],*(Path(x) for x in sys.argv[2:]))
