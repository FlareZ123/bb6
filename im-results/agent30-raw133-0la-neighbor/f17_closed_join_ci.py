#!/usr/bin/env python3
"""Consume the exact accepted two-residual receiver and both accepted leaf Covers."""
import time
import subprocess
from pathlib import Path
import join5_ci as b
import grouped_ci as g
import f15_recovery_ci as f

HERE=Path(__file__).resolve().parent
PINS={
    "v20two":[47849930409,16075292045,"7eb5863f01a36ac0c538f58f729a8e095375329f36ccc27796eaba405ee61b38","Agent10Raw133Join6V20Two"],
    "f17leaves":[47853420796,16073957636,"7ca2f4a2b4a336ae420cc7623fd7f0147cc7654643398bffdcc7ffeb9d06a967","F17PushdownCover"],
}
b.PINS.update(PINS)
stage=Path("/tmp/raw133-closed-input")
out=Path("/tmp/raw133-closed-out")
for key in PINS:
    for delay in (0,5,10,30,60):
        if delay: time.sleep(delay)
        try:
            b.fetch_pin(key,stage/key)
            break
        except subprocess.CalledProcessError:
            if delay==60: raise
f.merge(stage,out)
roots=[HERE/"Agent30Raw133Join6Closed.lean"]
names=["BB6.Agent30Raw133Join6Closed."+x for x in ("exact0","exact5","remaining_cover","f17_cover","six_hole_cover")]
data=g.compile_sources(roots,out,f.copied_sources(stage),b.bundle(out),[Path(__file__)],names,jobs=2)
assert {x[3] for x in PINS.values()}<=set(data["precompiled_core"]["reused_modules"])
print("EXACT SIX-HOLE E0=0LA CYLINDER CLOSED: ALL 25^6 LABELLED COMPLETIONS",flush=True)
