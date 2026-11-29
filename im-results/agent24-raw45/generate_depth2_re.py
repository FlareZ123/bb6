#!/usr/bin/env python3
"""Complete candidate Cover for the literal Raw45 B1=0RE, E1=1RD cylinder."""
import argparse
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as ext

KEY = 're1rd'
PARENT = '1RB---_1RC0RE_0RD---_1LD1RB_---1RD_------'
GRAFTS = {
    '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LA0RF': 'rf',
    '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LA1LC': 'lc',
    '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LA1RB': 'rb',
    '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LA1RE': 're',
}
MODULE = 'Raw45D2RE1RDCounter'

def emit_tree(t, bank):
    if t[0] == 'external' and t[1].startswith(MODULE + ':'):
        v = t[1].split(':')[1]
        ns = 'BB6.Agent24' + MODULE
        return f'.proven ({ns}.table .{v}) ({ns}.never .{v})'
    return ext.emit_tree(t, bank)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('key', choices=[KEY])
    ap.add_argument('out', type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    ext.EXTERNAL = {p: MODULE + ':' + v for p,v in GRAFTS.items()}
    base.PARENTS = {KEY: PARENT}
    base.BOUND = ext.BOUND
    base.audit = ext.audit
    base.emit_tree = emit_tree
    base.emit_child = ext.emit_child
    base.emit_parent(args.out, KEY)

if __name__ == '__main__':
    main()
