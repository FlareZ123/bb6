#!/usr/bin/env python3
"""B1=1RC five-hole Covers, reusing the identical holdout roster under B1 substitution."""
import generate_depth2_ld as ld

gen = ld.gen
gen.PARENTS["aa"] = "1RB---_1RC1RC_0RD0LA_1LD1RB_------_------"
gen.MACHINES["aa"] = []
gen.PARENTS["ab"] = "1RB---_1RC1RC_0RD0LE_1LD1RB_------_------"
gen.MACHINES["ab"] = [
    "1RB1RF_1RC1RC_0RD0LE_1LD1RB_1LF1LC_1RA---",
    "1RB0RE_1RC1RC_0RD0LE_1LD1RB_1RF1LE_---1RA",
    "1RB1RF_1RC1RC_0RD0LE_1LD1RB_1RF1LE_---1RA",
    "1RB1RA_1RC1RC_0RD0LE_1LD1RB_---1LF_1RA1LE",
]
for old, new in zip("tuvw", ("ac", "ad", "ae", "af")):
    gen.PARENTS[new] = gen.PARENTS[old].replace("_1RC0LD_", "_1RC1RC_")
    gen.MACHINES[new] = [m.replace("_1RC0LD_", "_1RC1RC_") for m in gen.MACHINES[old]]
gen.extended.EXTERNAL["1RB---_1RC1RC_0RD1RE_1LD1RB_1LF1RA_0RA0LF"] = "Raw45D2R1CRECounter"

if __name__ == "__main__":
    gen.main()
