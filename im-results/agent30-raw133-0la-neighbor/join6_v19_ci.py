#!/usr/bin/env python3
"""Consume the independently accepted F03 parent Cover into accepted V19."""
import json
import sys
from pathlib import Path
import join5_ci as base
import grouped_ci as g

HERE = Path(__file__).resolve().parent
PINS = HERE / "join6-v19-pins.json"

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
    ns = "BB6.Agent10Raw133Join6V19."
    names = [ns + x for x in ("f03_identity","split_exact","six_hole_cover_of_remaining","coarse_count","coarse_holes","cylinder_mass_sum")]
    data = g.compile_sources([HERE / "Agent10Raw133Join6V19.lean"], out, sources,
                             base.bundle(merged), [PINS, Path(__file__)], names, jobs=2)
    assert {"Agent10Raw133Join6V18","F03Closed"} <= set(data["precompiled_core"]["reused_modules"])
    print("SIX-HOLE V19: F03 and F22 closed; 6 coarse five-hole obligations", flush=True)

if __name__ == "__main__":
    main(*(Path(x) for x in sys.argv[1:]))
