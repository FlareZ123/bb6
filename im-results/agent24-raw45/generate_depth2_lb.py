#!/usr/bin/env python3
"""Isolated B1=1LB depth-two audit generator.

Uses the shared deterministic scanner and checker emitters, but owns its
module/namespace names (LB-prefixed) and literal external graft table.
"""
import argparse
from pathlib import Path
from hashlib import sha256
import generate_depth2_covers as base
import generate_depth2_extended as ext
import sweep_synth as synth

KEYS = ('t','u','v','w','x','y','z','aa','ab','ac','ad')
PARENTS = {'lb'+k:base.PARENTS[k] for k in KEYS}
EXTERNAL = {
    '1RB0RA_1RC1LB_0RD0LE_1LD1RB_1RA1LF_1LE---': 'Raw45LBZeroCounter',
    '1RB---_1RC1LB_0RD1LE_1LD1RB_1RD0LF_0LA0LC': 'Raw45LBStack',
    '1RB0RE_1RC1LB_0RD0LA_1LD1RB_1RF1LE_---1RA': 'Raw45D2LBGrowthTA:false',
    '1RB0LE_1RC1LB_0RD1LA_1LD1RB_1LF0RC_0LB---': 'Raw45D2LBGrowthU',
    '1RB0LF_1RC1LB_0RD1LA_1LD1RB_0LB---_1LE0RC': 'Raw45D2LBGrowthUSwap',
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

def make_audit(out):
    def audit(p, stats):
        m = base.fmt(p)
        if m in ext.EXTERNAL:
            stats['external'] += 1
            return ('external', ext.EXTERNAL[m])
        r = ext.scan_fast(p,100)
        if r[0] == 'open':
            for k in range(1,9):
                c = base.ngram(p,k)
                if c is not None:
                    stats['ngram'] += 1
                    return ('ngram',p,c)
            r = ext.scan_fast(p,1000,64)
        if r[0] == 'open':
            r = ext.scan_fast(p,ext.BOUND-6,64)
        if r[0] == 'open':
            proof = synth.discover(p,4000,250) or synth.discover(p,4000,250,multi=True)
            if proof is None:
                raise RuntimeError(f'undecided LB residual: {m}')
            mod = 'Raw45D2LBAffine'+sha256(m.encode()).hexdigest()[:16]
            (out/(mod+'.lean')).write_text(synth.emit(p,mod,proof),encoding='utf-8')
            ext.EXTERNAL[m] = mod
            stats['affine'] += 1
            print(f'{mod}: {m}, entry={proof[0]}, epoch={proof[3]}n+{proof[4]}',flush=True)
            return ('external',mod)
        if r[0] == 'cycle':
            stats['cycle'] += 1
            return r
        _,n,s = r
        stats['max_query'] = max(stats['max_query'],n)
        if n+6>ext.BOUND:
            raise RuntimeError(f'query exceeds bound: {m}, {n}')
        if p.count(-1)==1:
            stats['last'] += 1
            return ('last',n,s)
        stats['split'] += 1
        return ('split',n,s,[audit(base.refine(p,s,mv),stats) for mv in range(24)])
    return audit

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('key', choices=[*KEYS,'all'])
    ap.add_argument('out', type=Path)
    args = ap.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    ext.EXTERNAL = EXTERNAL
    base.PARENTS = PARENTS
    base.BOUND = ext.BOUND
    base.audit = make_audit(args.out)
    base.emit_tree = emit_tree
    base.emit_child = ext.emit_child
    for key in KEYS if args.key == 'all' else (args.key,):
        base.emit_parent(args.out,'lb'+key)

if __name__ == '__main__':
    main()
