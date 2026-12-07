#!/usr/bin/env python3
"""Consume independently accepted F14, F16 and F20 into V20, without using V21."""
import json
import sys
from pathlib import Path
import join5_ci as base
import grouped_ci as g

HERE = Path(__file__).resolve().parent
PINS = HERE / "join6-v20three-pins.json"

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
    ns = "BB6.Agent10Raw133Join6V20Three."
    names = [ns + x for x in ("exact_forward","exact_reverse","solved_cover","six_hole_cover_of_remaining","coarse_count","coarse_holes","cylinder_mass_sum")]
    data = g.compile_sources([HERE / "Agent10Raw133Join6V20Three.lean"], out, sources,
                             base.bundle(merged), [PINS, Path(__file__)], names, jobs=2)
    assert {"Agent10Raw133Join6V20","F14Closed","Agent10Raw133F16","Agent10Raw133F20Closed"} <= set(data["precompiled_core"]["reused_modules"])
    print("V20Three: only F15 and F17 coarse obligations", flush=True)

if __name__ == "__main__":
    main(*(Path(x) for x in sys.argv[1:]))
