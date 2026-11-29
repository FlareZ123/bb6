#!/usr/bin/env python3
"""Isolated B1=1LB depth-two audit generator.

Uses the shared deterministic scanner and checker emitters, but owns its
module/namespace names (LB-prefixed) and literal external graft table.
"""
import argparse
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as ext

KEYS = ('t','u','v','w','x','y','z','aa','ab','ac','ad')
PARENTS = {'lb'+k:base.PARENTS[k] for k in KEYS}
EXTERNAL = {
    '1RB0RE_1RC1LB_0RD0LA_1LD1RB_1RF1LE_---1RA': 'Raw45D2LBGrowthTA:false',
    '1RB0LE_1RC1LB_0RD1LA_1LD1RB_1LF0RC_0LB---': 'Raw45D2LBGrowthU',
    '1RB1RF_1RC1LB_0RD0LE_1LD1RB_1RF0RE_---1RA': 'Raw45D2LBGrowthTA:true',
}

def emit_tree(t, bank):
    if t[0] == 'external':
        mod, *args = t[1].split(':')
        ns = 'BB6.Agent24'+mod
        if args:
            v, = args
            return f'.proven ({ns}.table {v}) ({ns}.never {v})'
        return f'.proven {ns}.table {ns}.never'
    return ext.old_emit_tree(t, bank)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('key', choices=[*KEYS,'all'])
    ap.add_argument('out', type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    ext.EXTERNAL = EXTERNAL
    base.PARENTS = PARENTS
    base.BOUND = ext.BOUND
    base.audit = ext.audit
    base.emit_tree = emit_tree
    base.emit_child = ext.emit_child
    for key in KEYS if args.key == 'all' else (args.key,):
        base.emit_parent(args.out,'lb'+key)

if __name__ == '__main__':
    main()
