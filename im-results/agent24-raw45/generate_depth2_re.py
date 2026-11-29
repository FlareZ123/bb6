#!/usr/bin/env python3
"""Complete candidate Covers for Raw45 B1=0RE, E1=1RD or 1RE."""
import argparse
from pathlib import Path
import generate_depth2_covers as base
import generate_depth2_extended as ext
import sweep_synth as synth
from generate_depth2_ra import short_packets

PARENTS = {
    're1rd': '1RB---_1RC0RE_0RD---_1LD1RB_---1RD_------',
    're1re': '1RB---_1RC0RE_0RD---_1LD1RB_---1RE_------',
}
COUNTER = 'Raw45D2RE1RDCounter'
PAIR = 'Raw45D2RE1REPair'
DOUBLE = 'Raw45D2RE1REDoubleCounter'
AFFINE = 'Raw45D2RE1REAffine'
GRAFTS = {
    're1rd': {
        '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LA0RF': COUNTER + ':rf',
        '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LA1LC': COUNTER + ':lc',
        '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LA1RB': COUNTER + ':rb',
        '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RD_0LA1RE': COUNTER + ':re',
    },
    're1re': {
        '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RE_0LA1LC': COUNTER + ':lcre',
        '1RB0LF_1RC0RE_0RD---_1LD1RB_1LF1RE_0LA1RB': COUNTER + ':rbre',
        '1RB1LA_1RC0RE_0RD1LE_1LD1RB_1LF1RE_---0LA': PAIR + ':false',
        '1RB1LA_1RC0RE_0RD1RE_1LD1RB_1LF1RE_---0LA': PAIR + ':true',
        '1RB1LC_1RC0RE_0RD0LC_1LD1RB_1RF1RE_1LA---': DOUBLE,
        '1RB0LE_1RC0RE_0RD0LF_1LD1RB_1LC1RE_1LA---': AFFINE,
    },
}

def emit_tree(t, bank):
    if t[0] == 'external' and ':' in t[1]:
        mod, v = t[1].split(':')
        if mod in (COUNTER, PAIR):
            ns = 'BB6.Agent24' + mod
            arg = '.' + v if mod == COUNTER else v
            return f'.proven ({ns}.table {arg}) ({ns}.never {arg})'
    return ext.emit_tree(t, bank)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('key', choices=PARENTS)
    ap.add_argument('out', type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    ext.EXTERNAL = GRAFTS[args.key].copy()
    if args.key == 're1re':
        machine = next(m for m, mod in ext.EXTERNAL.items() if mod == AFFINE)
        p = base.parse(machine)
        result = synth.discover(p)
        if result is None or (result[0],result[3],result[4]) != (1,108,80):
            raise RuntimeError('unexpected affine recurrence')
        (args.out / (AFFINE + '.lean')).write_text(
            synth.emit(p, AFFINE, short_packets(p, result)), encoding='utf-8')
    base.PARENTS = PARENTS
    base.BOUND = ext.BOUND
    base.audit = ext.audit
    base.emit_tree = emit_tree
    base.emit_child = ext.emit_child
    base.emit_parent(args.out, args.key)

if __name__ == '__main__':
    main()
