"""Broader discovery window for the existing one-parameter sweep prover.

Discovery is untrusted; the unchanged Lean proof generator certifies every
finite phase, sweep induction, and positive-progress recurrence.
"""
import generate_sweeps as one

def candidate(p, ev, events=160, window=24, max_block=32):
    for i,(t,side,c) in enumerate(ev[:events]):
        for j in range(i+1,min(i+window,len(ev))):
            _,s2,d=ev[j]
            if side!=s2 or c.q!=d.q:
                continue
            delta=d.h0-c.h0
            if side=='L' and c.l.pre==d.l.pre=='':
                a,b,active=c.r.pre,d.r.pre,'R'
            elif side=='R' and c.r.pre==d.r.pre=='':
                a,b,active=c.l.pre,d.l.pre,'L'
            else:
                continue
            diff=len(b)-len(a)
            if not 1<=diff<=max_block:
                continue
            for k in range(len(a)+1):
                if b[:k]!=a[:k] or b[k+diff:]!=a[k:]:
                    continue
                block=b[k:k+diff]
                predicted=a[:k]+block*2+a[k:]
                if not any(e[1]==side and e[2].q==c.q and e[2].h0==c.h0+2*delta
                    and (e[2].r.pre if active=='R' else e[2].l.pre)==predicted
                    for e in ev[j+1:j+window]):
                    continue
                w=one.W(a[:k],block,a[k:])
                v=one.W(a[:k]+block,block,a[k:])
                start=one.C(c.q,0,0,one.W() if active=='R' else w,w if active=='R' else one.W())
                target=one.C(c.q,delta,0,one.W() if active=='R' else v,v if active=='R' else one.W())
                result=one.pump(p,start,target,maxsteps=600)
                if result:
                    return t,c,start,target,result
    return None
