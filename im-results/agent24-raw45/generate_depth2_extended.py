#!/usr/bin/env python3
"""Extend the deterministic Raw45 audit using source-proved growth grafts."""
import argparse
from collections import Counter
from pathlib import Path
import generate_depth2_covers as base

PARENTS = {
    'e':'1RB---_1RC0LC_0RD0RE_1LD1RB_------_------',
    'f':'1RB---_1RC0LD_0RD0LE_1LD1RB_------_------',
    'g':'1RB---_1RC0LE_0RD---_1LD1RB_---0LC_------',
}
EXTERNAL = {
    '1RB1LF_1RC0LC_0RD0RE_1LD1RB_0LF---_0LA0LB': 'Raw45D2ERGrowthDouble',
    '1RB1LB_1RC0LC_0RD0RE_1LD1RB_1RF0RC_---1LA': 'Raw45D2ERGrowthSimple',
    '1RB0RE_1RC0LD_0RD0LE_1LD1RB_1RF1LE_---1RA': 'Raw45D2DLGrowth:0',
    '1RB1RF_1RC0LD_0RD0LE_1LD1RB_1RF1LE_---1RA': 'Raw45D2DLGrowth:1',
    '1RB1RA_1RC0LD_0RD0LE_1LD1RB_---1LF_1RA1LE': 'Raw45D2DLGrowth:2',
    '1RB1RF_1RC0LD_0RD0LE_1LD1RB_1LF1LC_1RA---': 'Raw45D2DLGrowth:3',
    '1RB---_1RC0LE_0RD0LE_1LD1RB_0LF0LC_1RF1RA': 'Raw45D2ELCGrowth:false:neverL',
    '1RB---_1RC0LE_0RD0LE_1LD1RB_0RF0LC_1RF1RA': 'Raw45D2ELCGrowth:true:neverR',
}
BOUND = 10000

def scan_fast(p,cap,look=32):
    off=cap+2;h=off;q=0;t=0;heads=[];hist=[[] for _ in range(6)]
    for n in range(cap+1):
        low=high=h;last=n
        for e,eh,et in reversed(hist[q][-look:]):
            for x in heads[e:last]:low=min(low,x);high=max(high,x)
            last=e;delta=h-eh
            if delta>=0 and et>>low==t>>(low+delta):return ('cycle',e,n-e,True,low-off)
            if delta<=0 and (et&((1<<(high+1))-1))==(t&((1<<(high+delta+1))-1))<<(-delta):return ('cycle',e,n-e,False,high-off)
        s=2*q+((t>>h)&1);m=p[s]
        if m<0:return ('query',n,s)
        hist[q].append((n,h,t));heads.append(h);w,r,q=base.MOVES[m]
        t=t|(1<<h) if w else t&~(1<<h);h+=1 if r else -1
    return ('open',)

def audit(p,stats):
    ext=EXTERNAL.get(base.fmt(p))
    if ext is not None:
        stats['external']+=1
        return ('external',ext)
    r=scan_fast(p,100)
    if r[0]=='open':
        for k in range(1,9):
            c=base.ngram(p,k)
            if c is not None:
                stats['ngram']+=1
                return ('ngram',p,c)
        r=scan_fast(p,1000,64)
    if r[0]=='open':r=scan_fast(p,BOUND-6,64)
    if r[0]=='cycle':
        stats['cycle']+=1
        return r
    if r[0]!='query':raise RuntimeError(f'undecided residual: {base.fmt(p)}')
    _,n,s=r;stats['max_query']=max(stats['max_query'],n)
    if n+6>BOUND:raise RuntimeError(f'query exceeds conservative weighted bound: {n}')
    if p.count(-1)==1:
        stats['last']+=1
        return ('last',n,s)
    stats['split']+=1
    return ('split',n,s,[audit(base.refine(p,s,m),stats) for m in range(24)])

old_emit_tree=base.emit_tree
old_emit_child=base.emit_child

def emit_tree(t,bank):
    if t[0]=='external':
        # Source modules use BB6.Agent24Raw45D2... verbatim.
        mod,*args=t[1].split(':')
        ns='BB6.Agent24'+mod
        if len(args)==2:
            return f'.proven ({ns}.table {args[0]}) {ns}.{args[1]}'
        if args:
            v=args[0]
            proof=f'{ns}.neverAlt' if v=='3' else f'({ns}.never {v} (by decide))'
            return f'.proven ({ns}.table {v}) {proof}'
        return f'.proven {ns}.table {ns}.never'
    return old_emit_tree(t,bank)

def emit_child(out,prefix,i,p,t):
    mod,ns=old_emit_child(out,prefix,i,p,t)
    path=out/(mod+'.lean')
    text=path.read_text(encoding='utf-8')
    # Only import the growth modules actually referenced by this child.
    imports=''.join(f'import {m}\n' for m in sorted({v.split(':')[0] for v in EXTERNAL.values()}) if f'BB6.Agent24{m}.table' in text)
    if imports:path.write_text(imports+text,encoding='utf-8')
    return mod,ns

def main():
    ap=argparse.ArgumentParser();ap.add_argument('key',choices=list(PARENTS));ap.add_argument('out',type=Path);args=ap.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    base.PARENTS=PARENTS;base.BOUND=BOUND;base.audit=audit;base.emit_tree=emit_tree;base.emit_child=emit_child
    base.emit_parent(args.out,args.key)

if __name__=='__main__':main()
