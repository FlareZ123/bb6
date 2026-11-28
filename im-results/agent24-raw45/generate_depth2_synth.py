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

def main():
    ap=argparse.ArgumentParser();ap.add_argument('key',choices=list(PARENTS));ap.add_argument('out',type=Path);args=ap.parse_args()
    key,out=args.key,args.out;out.mkdir(parents=True,exist_ok=True)
    for i,m in enumerate(MACHINES[key]):
        mod=f'Raw45D2Auto{key.upper()}Growth{i:02d}';p=base.parse(m)
        proof=synth.discover(p,4000,250)
        if not proof:raise RuntimeError(f'no recurrence: {m}')
        (out/(mod+'.lean')).write_text(synth.emit(p,mod,proof),encoding='utf-8')
        extended.EXTERNAL[m]=mod
        print(f'{mod}: {m}, entry={proof[0]}, epoch={proof[3]}n+{proof[4]}',flush=True)
    base.PARENTS=PARENTS;base.BOUND=extended.BOUND;base.audit=extended.audit;base.emit_tree=extended.emit_tree;base.emit_child=extended.emit_child
    base.emit_parent(out,key)

if __name__=='__main__':main()
