#!/usr/bin/env python3
"""Join two source-accepted six-hole Covers at the original E0=0LA root."""
from pathlib import Path
import subprocess,time
import join5_ci as b
import grouped_ci as g
import f15_recovery_ci as f

HERE=Path(__file__).resolve().parent
b.PINS.update({
    "a05":[47855650339,16077316500,"d5da86284e682e3c9930e711ceeb8991c952ffb14e8e6bd95e2d6996d1b95f70","Agent30Raw133Join6Closed"],
    "a19":[47859958136,16079566159,"b04e1a1bddb6b036a37bfc11a88f277b331c64d43987100faeaeb957f24e092b","Agent10Raw133A19"],
})
stage=Path("/tmp/raw133-join7v2-stage")
merged=Path("/tmp/raw133-join7v2-merged")
out=Path("/tmp/raw133-join7v2-out")
for key in ("a05","a19"):
    for delay in (0,5,10,30,60):
        if delay: time.sleep(delay)
        try:
            b.fetch_pin(key,stage/key)
            break
        except subprocess.CalledProcessError:
            if delay==60: raise
f.merge(stage,merged)
names=["BB6.Agent10Raw133Join7V2."+n for n in ("a05_identity","a19_identity","checked","frontier_count","frontier_holes","frontier_mass","cover_of_remaining")]
data=g.compile_sources([HERE/"Agent10Raw133Join7V2.lean"],out,
    f.copied_sources(stage),b.bundle(merged),[Path(__file__)],names,jobs=2)
assert {"Agent30Raw133Join6Closed","Agent10Raw133A19"} <= set(data["precompiled_core"]["reused_modules"])
print("EXACT SEVEN-HOLE RECEIVER: 20 SIX-HOLE OBLIGATIONS; MASS 4882812500",flush=True)
