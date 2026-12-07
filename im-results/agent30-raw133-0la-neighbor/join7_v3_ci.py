#!/usr/bin/env python3
"""Consume V2 and four accepted six-hole Covers without rebuilding them."""
from pathlib import Path
import subprocess,time
import join5_ci as b
import grouped_ci as g
import f15_recovery_ci as f

HERE=Path(__file__).resolve().parent
b.PINS.update({
    "v2":[47865193826,16080632859,"51bc47d9228a2856112bba7f5b7be81afab7a5ea132297c0a9d1d5a099ca7873","Agent10Raw133Join7V2"],
    "a06":[47864474186,16082780560,"795b9b0d4abf0babf77944bd10c0eb273479d196b619939b8f6fb4619d7a57b8","Agent10Raw133A06"],
    "a07":[47862292546,16081172148,"ce0baa3b5ea07e887842eea9d614344fe2245bbd461f615dc8358a44576f193d","Agent10Raw133A07"],
    "a08":[47862304256,16080858441,"f99ef4bb4f98f93e96ef51560b3a3e42bb9189018589a7ea5ae66fc306091383","Agent10Raw133A08"],
    "a20":[47864485266,16081208655,"62b59cd474ca4d6c8d7ad4ff34f24202412ec6d8d5c5893fa031e8a973c6f729","Agent10Raw133A20"],
})
stage=Path("/tmp/raw133-join7v3-stage")
merged=Path("/tmp/raw133-join7v3-merged")
out=Path("/tmp/raw133-join7v3-out")
for key in ("v2","a06","a07","a08","a20"):
    for delay in (0,5,10,30,60):
        if delay: time.sleep(delay)
        try:
            b.fetch_pin(key,stage/key)
            break
        except subprocess.CalledProcessError:
            if delay==60: raise
f.merge(stage,merged)
names=["BB6.Agent10Raw133Join7V3."+n for n in ("a05_identity","a19_identity","a06_identity","a07_identity","a08_identity","a20_identity","checked","frontier_count","frontier_holes","frontier_mass","cover_of_remaining")]
data=g.compile_sources([HERE/"Agent10Raw133Join7V3.lean"],out,
    f.copied_sources(stage),b.bundle(merged),[Path(__file__)],names,jobs=2)
assert {"Agent10Raw133Join7V2","Agent10Raw133A06","Agent10Raw133A07","Agent10Raw133A08","Agent10Raw133A20"} <= set(data["precompiled_core"]["reused_modules"])
print("EXACT SEVEN-HOLE RECEIVER: 16 SIX-HOLE OBLIGATIONS; MASS 3906250000",flush=True)
