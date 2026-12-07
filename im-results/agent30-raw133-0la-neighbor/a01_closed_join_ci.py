#!/usr/bin/env python3
"""Join the two exact A01 residuals with accepted gap-word proof."""
from pathlib import Path
import sys
import join5_ci as b
import grouped_ci as g
import f15_recovery_ci as f

HERE=Path(__file__).resolve().parent
assert len(sys.argv)==4
run,artifact,digest=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
assert len(digest)==64 and all(c in '0123456789abcdef' for c in digest)
pins={
    "a01":[run,artifact,digest,"Agent10Raw133A01"],
    "gap":[47895046056,16094501248,"cacc4acb75847d0c120c896b1dfed970ef6b9c3cd96a3b90f62f5b33effea598","A01GapProof"],
}
b.PINS.update(pins)
stage=Path("/tmp/raw133-a01-close-input")
merged=Path("/tmp/raw133-a01-close-merged")
out=Path("/tmp/raw133-a01-close-out")
for key in pins:
    b.fetch_pin(key,stage/key)
f.merge(stage,merged)
names=["BB6.Agent10Raw133A01Closed."+n for n in ("fine_exact","fine_reverse","solved_cover","cover")]
data=g.compile_sources([HERE/"Agent10Raw133A01Closed.lean"],out,
    f.copied_sources(stage),b.bundle(merged),[Path(__file__)],names,jobs=2)
assert {x[3] for x in pins.values()}<=set(data["precompiled_core"]["reused_modules"])
print("EXACT A01 SIX-HOLE CYLINDER CLOSED: ALL 25^6 LABELLED COMPLETIONS",flush=True)
