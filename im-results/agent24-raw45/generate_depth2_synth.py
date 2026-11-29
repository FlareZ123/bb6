#!/usr/bin/env python3
"""Close depth-two parents using discovered, kernel-checked sweep induction."""
import argparse
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as extended
import sweep_synth as synth

PARENTS={
    'h':'1RB---_1RC0LE_0RD---_1LD1RB_---1RB_------',
    'i':'1RB---_1RC0RC_0RD0LE_1LD1RB_------_------',
    'j':'1RB---_1RC0RC_0RD1RE_1LD1RB_------_------',
    'k':'1RB---_1RC0RE_0RD---_1LD1RB_---1LB_------',
}
MACHINES={
    'h':[
        '1RB1LF_1RC0LE_0RD1RE_1LD1RB_1LA1RB_---1LA',
        '1RB1LA_1RC0LE_0RD1RF_1LD1RB_---1RB_0LA1RE',
        '1RB1LA_1RC0LE_0RD1RF_1LD1RB_---1RB_1LA1RE',
    ],
    'i':[
        '1RB1LF_1RC0RC_0RD0LE_1LD1RB_0LA1RA_---0LA',
        '1RB1LF_1RC0RC_0RD0LE_1LD1RB_1LA---_0LB1LE',
        '1RB---_1RC0RC_0RD0LE_1LD1RB_1LF1RA_0LA1LB',
        '1RB1LE_1RC0RC_0RD0LE_1LD1RB_1LF---_1LA1LC',
    ],
    'j':[
        '1RB0RB_1RC0RC_0RD1RE_1LD1RB_0LF1LA_---0LE',
        '1RB1LE_1RC0RC_0RD1RE_1LD1RB_1LF0LA_---0LE',
        '1RB0RB_1RC0RC_0RD1RE_1LD1RB_1LF0LA_---1LE',
        '1RB0RB_1RC0RC_0RD1RE_1LD1RB_1LF1LA_---1LE',
    ],
    'k':[
        '1RB0RC_1RC0RE_0RD1LF_1LD1RB_1RA1LB_---0LE',
        '1RB0RC_1RC0RE_0RD1LF_1LD1RB_---1LB_0RB0RA',
        '1RB1LF_1RC0RE_0RD1RE_1LD1RB_1LA1LB_---1LA',
        '1RB1LA_1RC0RE_0RD1RF_1LD1RB_---1LB_0LA1RD',
    ],
}

PARENTS.update({
    "l": "1RB---_1RC0RC_0RD1LE_1LD1RB_------_------",
    "m": "1RB---_1RC0RC_0RD0RE_1LD1RB_------_------",
    "n": "1RB0RE_1RC0LA_0RD---_1LD1RB_------_------",
    "o": "1RB0RE_1RC1LA_0RD---_1LD1RB_------_------"
})
MACHINES.update({
    "l": [
        "1RB1LF_1RC0RC_0RD1LE_1LD1RB_0LA1RD_---0LA",
        "1RB1LF_1RC0RC_0RD1LE_1LD1RB_0LA1RD_---0LE",
        "1RB1LF_1RC0RC_0RD1LE_1LD1RB_0LA1RD_---0RC",
        "1RB1LB_1RC0RC_0RD1LE_1LD1RB_0LF1LC_---0LA",
        "1RB---_1RC0RC_0RD1LE_1LD1RB_0LF1RD_1LA1LB",
        "1RB1LF_1RC0RC_0RD1LE_1LD1RB_0LF---_1LA1LC",
        "1RB1RF_1RC0RC_0RD1LE_1LD1RB_1LB0RA_---1RA",
        "1RB1RA_1RC0RC_0RD1LE_1LD1RB_1LF---_0RA1LB",
        "1RB1LF_1RC0RC_0RD1LE_1LD1RB_1RA1RD_---0LA"
    ],
    "m": [
        "1RB0RF_1RC0RC_0RD0RE_1LD1RB_0RC0RA_---0RE",
        "1RB0RF_1RC0RC_0RD0RE_1LD1RB_0RC0RA_---1LE",
        "1RB1RF_1RC0RC_0RD0RE_1LD1RB_0RC0RA_---1LB",
        "1RB0RE_1RC0RC_0RD0RE_1LD1RB_0RC0RF_---0RA",
        "1RB1LE_1RC0RC_0RD0RE_1LD1RB_0RC0RF_---0RA",
        "1RB---_1RC0RC_0RD0RE_1LD1RB_0RC0RF_---0RC",
        "1RB1LB_1RC0RC_0RD0RE_1LD1RB_0RC0RF_---1RA",
        "1RB0RE_1RC0RC_0RD0RE_1LD1RB_0RC1RF_---0LA",
        "1RB1LE_1RC0RC_0RD0RE_1LD1RB_0RC1RF_---0LA",
        "1RB---_1RC0RC_0RD0RE_1LD1RB_0RC1RF_---0LC",
        "1RB0RB_1RC0RC_0RD0RE_1LD1RB_0RC1RF_---1LA",
        "1RB---_1RC0RC_0RD0RE_1LD1RB_0RD0RF_---0RE",
        "1RB0RC_1RC0RC_0RD0RE_1LD1RB_0RD1RF_---1LA",
        "1RB---_1RC0RC_0RD0RE_1LD1RB_0RD1RF_---1LB",
        "1RB---_1RC0RC_0RD0RE_1LD1RB_1LE1LF_0RB0LA",
        "1RB---_1RC0RC_0RD0RE_1LD1RB_1LE1LF_0RC0LA"
    ],
    "n": [
        "1RB0RE_1RC0LA_0RD---_1LD1RB_0LE1RF_0RF0LB",
        "1RB0RE_1RC0LA_0RD---_1LD1RB_0LE1RF_0RF0RB",
        "1RB0RE_1RC0LA_0RD---_1LD1RB_0LE1RF_0RF1RC",
        "1RB0RE_1RC0LA_0RD0RF_1LD1RB_1LB---_---0RC",
        "1RB0RE_1RC0LA_0RD1RF_1LD1RB_1LB0RC_---1LA",
        "1RB0RE_1RC0LA_0RD0RA_1LD1RB_1LE0LF_1LC---",
        "1RB0RE_1RC0LA_0RD0RC_1LD1RB_1LE0LF_1RB---",
        "1RB0RE_1RC0LA_0RD0RF_1LD1RB_1LE0RB_---0RC",
        "1RB0RE_1RC0LA_0RD0RC_1LD1RB_1LE1LF_0LA---",
        "1RB0RE_1RC0LA_0RD0RC_1LD1RB_1LE1LF_0RB---",
        "1RB0RE_1RC0LA_0RD1RE_1LD1RB_1LF0RB_0LA---",
        "1RB0RE_1RC0LA_0RD0RC_1LD1RB_1LF0LA_1LE---",
        "1RB0RE_1RC0LA_0RD0LE_1LD1RB_1LF0RB_1LE---"
    ],
    "o": [
        "1RB0RE_1RC1LA_0RD0RF_1LD1RB_---1LB_---0RC",
        "1RB0RE_1RC1LA_0RD1RF_1LD1RB_0RC1LB_---0LA",
        "1RB0RE_1RC1LA_0RD0RF_1LD1RB_0LA1LE_---0RC",
        "1RB0RE_1RC1LA_0RD0RF_1LD1RB_0LD1LE_---0RC",
        "1RB0RE_1RC1LA_0RD0RC_1LD1RB_1LF1LE_---0LA",
        "1RB0RE_1RC1LA_0RD0LD_1LD1RB_1LF1LE_---1LB",
        "1RB0RE_1RC1LA_0RD1RC_1LD1RB_1LF1LE_---1LB",
        "1RB0RE_1RC1LA_0RD0RF_1LD1RB_1RC1LE_---0RC",
        "1RB0RE_1RC1LA_0RD0RC_1LD1RB_0LA1LF_1LE---",
        "1RB0RE_1RC1LA_0RD0LA_1LD1RB_0RC1LF_1LE---",
        "1RB0RE_1RC1LA_0RD0RC_1LD1RB_1LB1LF_1LE---",
        "1RB0RE_1RC1LA_0RD0RC_1LD1RB_1RC1LF_1LE---",
        "1RB0RE_1RC1LA_0RD0RC_1LD1RB_---1LF_1LF0LA",
        "1RB0RE_1RC1LA_0RD1LF_1LD1RB_1RF1RA_1LC---"
    ]
})
extended.EXTERNAL['1RB0RF_1RC0RC_0RD1LE_1LD1RB_0RA---_0RC0LD']="Raw45D2RCNestedGrowth"

PARENTS["p"] = "1RB---_1RC0LC_0RD0LA_1LD1RB_------_------"
MACHINES["p"] = [
    "1RB0LE_1RC0LC_0RD0LA_1LD1RB_1LF---_1LA1LF",
    "1RB0LF_1RC0LC_0RD0LA_1LD1RB_1LA1LE_1LE---",
    "1RB1LE_1RC0LC_0RD0LA_1LD1RB_0LF1LA_0LB---",
    "1RB1LE_1RC0LC_0RD0LA_1LD1RB_0LF1LE_0LB---",
    "1RB1LE_1RC0LC_0RD0LA_1LD1RB_0LF---_0RC0RF",
    "1RB1LE_1RC0LC_0RD0LA_1LD1RB_1LF1LA_1LA---",
    "1RB1LE_1RC0LC_0RD0LA_1LD1RB_1LF1LE_1LA---",
    "1RB1LE_1RC0LC_0RD0LA_1LD1RB_1LF1LA_1RA---",
    "1RB1LF_1RC0LC_0RD0LA_1LD1RB_0LB---_0LE1LA",
    "1RB1LF_1RC0LC_0RD0LA_1LD1RB_0LB---_0LE1LF",
    "1RB1LF_1RC0LC_0RD0LA_1LD1RB_0RC0RE_0LE---",
    "1RB1LF_1RC0LC_0RD0LA_1LD1RB_1LA---_1LE1LA",
    "1RB1LF_1RC0LC_0RD0LA_1LD1RB_1LA---_1LE1LF",
    "1RB1LF_1RC0LC_0RD0LA_1LD1RB_1RA---_1LE1LA",
    "1RB1RE_1RC0LC_0RD0LA_1LD1RB_1LA1LF_---1LE",
    "1RB1RE_1RC0LC_0RD0LA_1LD1RB_1LF---_1LA1LF",
    "1RB1RF_1RC0LC_0RD0LA_1LD1RB_---1LF_1LA1LE",
    "1RB1RF_1RC0LC_0RD0LA_1LD1RB_1LA1LE_1LE---",
]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('key',choices=list(PARENTS));ap.add_argument('out',type=Path);args=ap.parse_args()
    key,out=args.key,args.out;out.mkdir(parents=True,exist_ok=True)
    for i,m in enumerate(MACHINES[key]):
        mod=f'Raw45D2Auto{key.upper()}Growth{i:02d}';p=base.parse(m)
        proof=synth.discover(p,4000,250) or synth.discover(p,4000,250,multi=True)
        if not proof:raise RuntimeError(f'no recurrence: {m}')
        (out/(mod+'.lean')).write_text(synth.emit(p,mod,proof),encoding='utf-8')
        extended.EXTERNAL[m]=mod
        print(f'{mod}: {m}, entry={proof[0]}, epoch={proof[3]}n+{proof[4]}',flush=True)
    base.PARENTS=PARENTS;base.BOUND=extended.BOUND;base.audit=extended.audit;base.emit_tree=extended.emit_tree;base.emit_child=extended.emit_child
    base.emit_parent(out,key)

if __name__=='__main__':main()
