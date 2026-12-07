#!/usr/bin/env python3
"""Consume the accepted F20 conditional parent and its last exact literal."""
import json
import sys
from pathlib import Path
import join5_ci as base
import grouped_ci as g

HERE = Path(__file__).resolve().parent
PINS = HERE / "join6-f20-pins.json"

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
    ns = "BB6.Agent10Raw133F20Closed."
    names = [ns + x for x in ("fine_exact","fine_reverse","fine_discharge","cover")]
    data = g.compile_sources([HERE / "Agent10Raw133F20Closed.lean"], out, sources,
                             base.bundle(merged), [PINS, Path(__file__)], names, jobs=2)
    assert {"Agent10Raw133F20","F20AlternatingGrowthProof"} <= set(data["precompiled_core"]["reused_modules"])
    print("F20 exact parent Cover, all 25^5 labelled completions", flush=True)

if __name__ == "__main__":
    main(*(Path(x) for x in sys.argv[1:]))
