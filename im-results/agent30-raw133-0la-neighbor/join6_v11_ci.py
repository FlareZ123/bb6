#!/usr/bin/env python3
"""Receive the three exact accepted F08/F10/F19 parents into a new V11.
Use the complete source copies and checked objects in the accepted artifacts;
do not regenerate or rerun their FAR discovery. All source/import/object
identities are checked by the existing closure compiler and manifest merger.
"""
import json
import sys
from pathlib import Path
import join5_ci as base
import grouped_ci as g

HERE = Path(__file__).resolve().parent
PINS = HERE / "join6-v11-pins.json"

def main(inputs, merged, out):
    pins = json.loads(PINS.read_text())
    base.PINS.update(pins)
    for key in pins:
        base.fetch_pin(key, inputs / key)
    sources = []
    for key in pins:
        manifest, objects = base.bundle(inputs / key)
        data = json.loads(manifest.read_text())
        # Exact byte copies, checked again by lean_compile_closure.py.
        for entry in data["modules"]:
            path = objects / (entry["module"].replace(".", "/") + ".lean")
            assert path.is_file(), (key, entry["module"], "source missing")
            import hashlib
            assert hashlib.sha256(path.read_bytes()).hexdigest() == entry["source_sha256"], (key, entry["module"])
        sources.append(objects)
    base.run("python3", "tools/merge_lean_closure_manifests.py", inputs,
             "--expected-manifests", len(pins), "--hardlink",
             "--output-dir", merged / "compiled", "--manifest", merged / "manifest.json")
    ns = "BB6.Agent10Raw133Join6V11."
    names = [ns + x for x in ("f08_identity", "f10_identity", "f19_identity",
                              "checked", "frontier_count", "frontier_mass",
                              "frontier_exact", "six_hole_cover_of_remaining")]
    data = g.compile_sources([HERE / "Agent10Raw133Join6V11.lean"], out, sources,
                             base.bundle(merged), [PINS, Path(__file__)], names, jobs=2)
    assert {"Agent10Raw133F08", "Agent10Raw133F10", "Agent10Raw133F19",
            "Agent10Raw133F23", "Agent10Raw133F21Closed"} <= set(data["precompiled_core"]["reused_modules"])
    print("SIX-HOLE CUT V11: 8 exact residual ordinary children; labelled mass 78125000", flush=True)

if __name__ == "__main__":
    main(*(Path(x) for x in sys.argv[1:]))
