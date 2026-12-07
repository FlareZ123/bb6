#!/usr/bin/env python3
"""Exact receiving gate: consume the accepted six-hole A1=0LF Cover."""
from pathlib import Path
import subprocess,time
import join5_ci as b
import grouped_ci as g
import f15_recovery_ci as f

HERE=Path(__file__).resolve().parent
b.PINS["a05"]=[47855650339,16077316500,"d5da86284e682e3c9930e711ceeb8991c952ffb14e8e6bd95e2d6996d1b95f70","Agent30Raw133Join6Closed"]
stage=Path("/tmp/raw133-join7-stage")
out=Path("/tmp/raw133-join7-out")
for delay in (0,5,10,30,60):
    if delay: time.sleep(delay)
    try:
        b.fetch_pin("a05",stage/"a05")
        break
    except subprocess.CalledProcessError:
        if delay==60: raise
names=["BB6.Agent10Raw133Join7V1."+n for n in ("a05_identity","checked","frontier_count","frontier_holes","frontier_mass","cover_of_remaining")]
data=g.compile_sources([HERE/"Agent10Raw133Join7V1.lean"],out,
    f.copied_sources(stage),b.bundle(stage/"a05"),[Path(__file__)],names,jobs=2)
assert "Agent30Raw133Join6Closed" in data["precompiled_core"]["reused_modules"]
print("EXACT SEVEN-HOLE RECEIVER: 21 SIX-HOLE OBLIGATIONS; MASS 5126953125",flush=True)
