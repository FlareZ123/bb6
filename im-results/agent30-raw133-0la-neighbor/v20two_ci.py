#!/usr/bin/env python3
"""Consume four independently accepted exact source-closure artifacts."""
import time,subprocess
from pathlib import Path
import join5_ci as b
import grouped_ci as g
import f15_recovery_ci as f

HERE=Path(__file__).resolve().parent
PINS={
 "v20three":[47776459257,16041611336,"51598c7f5a8662a122172d62e1251fd371a298b63ecfc067b26ea9a691c70fec","Agent10Raw133Join6V20Three"],
 "f15":[47847233038,16073350335,"a376d6ac89bde8b24330e7e08f45ee4aeff249eba09fb2dd76f59f024fecabd0","Agent10Raw133F15Closed"],
 "f17":[47776621233,16040469562,"221315be7035fa2d3d356581ca0982dc4ee901ccf9249e9099478b1db7153076","Agent10Raw133F17"],
 "four":[47776804592,16041205487,"25531246d1fda4904f32cb4afd245115fd234ded92bd9831e1742d7e29232d01","F17FourDigit"],
}
b.PINS.update(PINS)
stage=Path("/tmp/v20two-input")
merged=Path("/tmp/v20two-merged")
out=Path("/tmp/v20two-out")
for key in PINS:
    for delay in (0,5,10,30,60):
        if delay: time.sleep(delay)
        try:
            b.fetch_pin(key,stage/key)
            break
        except subprocess.CalledProcessError:
            if delay==60: raise
f.merge(stage,merged)
roots=[HERE/(x+".lean") for x in ("F17Radix4","F17Radix4E1B","F17Radix4E1L","F17Radix4E1R","Agent10Raw133F17Two","Agent10Raw133Join6V20Two")]
names=["BB6.Agent10"+x+".cover" for x in ("F17Radix4","F17Radix4E1B","F17Radix4E1L","F17Radix4E1R")]
names+=["BB6.Agent10Raw133F17Two."+x for x in ("fine_exact","fine_reverse","cover_of_remaining","remaining_count")]
names+=["BB6.Agent10Raw133Join6V20Two."+x for x in ("exact_forward","exact_reverse","six_hole_cover_of_remaining","remaining_count","remaining_holes","cylinder_mass_sum")]
data=g.compile_sources(roots,out,f.copied_sources(stage),b.bundle(merged),[Path(__file__)],names,jobs=2)
assert {x[3] for x in PINS.values()}<=set(data["precompiled_core"]["reused_modules"])
print("EXACT SIX-HOLE CUT: TWO SINGLE-HOLE TABLES, LABELLED MASS 50",flush=True)
