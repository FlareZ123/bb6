#!/usr/bin/env python3
"""Discover affine zipper recurrences and emit original-source Lean proofs.

The learner is untrusted: every finite packet is proved by rfl, each sweep
uses SweepPumping, and every rotation uses the exact source rotate theorem.
"""
from dataclasses import dataclass
from collections import defaultdict
from functools import lru_cache
import generate_depth2_covers as base

# Word segments are (bit string, is_repeated_n_times).
def word(*parts):
    out=[]
    for p in parts:
        if isinstance(p,str): p=((p,False),) if p else ()
        for s,r in p:
            if not s:continue
            if out and not r and not out[-1][1]:out[-1]=(out[-1][0]+s,False)
            else:out.append((s,r))
    return tuple(out)

def const(w):return w[0][0] if w and not w[0][1] else ''
def rep(s):return ((s,True),) if s else ()
def at(w,n):return ''.join(s*n if r else s for s,r in w)
def next_phase(w):return word(*(word(s,rep(s)) if r else s for s,r in w))
def pop(w):
    if not w:return '0',()
    if w[0][1]:raise ValueError('variable head')
    s=w[0][0];return s[0],word(s[1:],w[1:])
def step(p,c):
    q,l,r=c;b,lt=pop(l);m=p[2*q+int(b)]
    if m<0:raise ValueError('hole')
    w,d,q=base.MOVES[m];w=str(w)
    if d:
        b,rt=pop(r);return q,word(b+w,lt),rt
    return q,lt,word(w,r)

def rawstep(p,c):
    q,l,r=c;m=p[2*q+int(l[:1] or '0')]
    if m<0:raise ValueError('hole')
    w,d,q=base.MOVES[m];w=str(w)
    if d:return q,(r[:1] or '0')+w+l[1:],r[1:]
    return q,l[1:],w+r

def frame_step(p,c):
    q,l,r=c
    if l[0]=='?':raise ValueError('tail read')
    m=p[2*q+int(l[0])]
    if m<0:raise ValueError('hole')
    w,d,q=base.MOVES[m];w=str(w)
    if d:
        if r[0]=='?':raise ValueError('tail read')
        return q,r[0]+w+l[1:],r[1:]
    return q,l[1:],w+r

@lru_cache(maxsize=200000)
def find_packet(p,q,lp,rp,I,left,maxk=160):
    c=(q,lp+(I if left else '')+'?',rp+('' if left else I)+'?')
    try:
        for k in range(1,maxk+1):
            c=frame_step(p,c);s,l,r=c
            if s!=q:continue
            if left and l==lp+'?' and r.startswith(rp):return k,r[len(rp):-1]
            if not left and r==rp+'?' and l.startswith(lp):return k,l[len(lp):-1]
    except ValueError:pass
    return None

@dataclass(frozen=True)
class Sweep:
    start:tuple; end:tuple; q:int; lp:str; rp:str; I:str; O:str; k:int; L:tuple; R:tuple; left:bool
@dataclass(frozen=True)
class Finite:
    start:tuple; end:tuple; k:int
@dataclass(frozen=True)
class Rotation:
    start:tuple; end:tuple; side:int; prefix:tuple; suffix:tuple; b:str; P:str; reverse:bool=False

def sweep(p,c):
    q,l,r=c;lc=const(l);rc=const(r);li=bool(lc);ri=bool(rc)
    best=None
    if li<len(l) and l[li][1]:
        I=l[li][0];L=l[li+1:]
        for i in range(min(len(rc),50)+1):
            rp=rc[:i];R=word(rc[i:],r[ri:]);a=find_packet(p,q,lc,rp,I,True)
            if a:
                k,O=a;end=q,word(lc,L),word(rp,rep(O),R)
                candidate=Sweep(c,end,q,lc,rp,I,O,k,L,R,True)
                if best is None or k<best.k:best=candidate
    if ri<len(r) and r[ri][1]:
        I=r[ri][0];R=r[ri+1:]
        for i in range(min(len(lc),50)+1):
            lp=lc[:i];L=word(lc[i:],l[li:]);a=find_packet(p,q,lp,rc,I,False)
            if a:
                k,O=a;end=q,word(lp,rep(O),L),word(rc,R)
                candidate=Sweep(c,end,q,lp,rc,I,O,k,L,R,False)
                if best is None or k<best.k:best=candidate
    return best

def rotate_once(c,side,only_front=False):
    w=c[side]
    for i,(s,r) in enumerate(w[:-1]):
        if only_front and i!=0:break
        t,tr=w[i+1]
        if r and not tr and s[0]==t[0]:
            b=s[0];P=s[1:];pre=w[:i];suf=word(t[1:],w[i+2:]);new=word(pre,b,rep(P+b),suf)
            d=list(c);d[side]=new;d=tuple(d)
            return Rotation(c,d,side,pre,suf,b,P)
    return None

def normalize(c):
    steps=[]
    while True:
        a=rotate_once(c,1) or rotate_once(c,2)
        if not a:return c,steps
        steps.append(a);c=a.end

def reverse_rotation(a):return Rotation(a.end,a.start,a.side,a.prefix,a.suffix,a.b,a.P,True)

def trace_symbolic(p,start,limit=700):
    target=(start[0],next_phase(start[1]),next_phase(start[2]));normtarget,rots=normalize(target)
    seen=set();c=start;steps=[];a=b=0;sw=0
    for _ in range(limit):
        if a or b:
            norm,rs=normalize(c)
            if norm==normtarget:
                return steps+rs+[reverse_rotation(x) for x in rots[::-1]],a,b
        if c in seen:return None
        seen.add(c)
        if sw>20:return None
        s=sweep(p,c)
        if s:
            # Avoid sweeps that merely undo an earlier variable transfer.
            if s.end in seen:return None
            steps.append(s);a+=s.k;sw+=1;c=s.end;continue
        try:d=step(p,c)
        except ValueError:
            r=rotate_once(c,1,True) or rotate_once(c,2,True)
            if not r:return None
            steps.append(r);c=r.end;continue
        if steps and isinstance(steps[-1],Finite):
            old=steps.pop();steps.append(Finite(old.start,d,old.k+1))
        else:steps.append(Finite(c,d,1))
        b+=1;c=d
    return None

def insertions(a,b):
    d=len(b)-len(a)
    if d==0:
        if a==b:yield word(a)
        return
    if not 0<d<=64:return
    # Every exact insertion position, shortest prefixes first.
    for i in range(len(a)+1):
        if b[:i]==a[:i] and b[i+d:]==a[i:]:yield word(a[:i],rep(b[i:i+d]),a[i:])

def insertions2(a,b):
    # Two independent block insertions, in source-coordinate order.
    d=len(b)-len(a)
    if not 2<=d<=64:return
    for i in range(len(a)+1):
        if a[:i]!=b[:i]:break
        for k in range(1,d):
            block=b[i:i+k]
            for j in range(i,len(a)+1):
                if a[i:j]!=b[i+k:j+k]:break
                if a[j:]==b[j+d:]:
                    yield word(a[:i],rep(block),a[i:j],rep(b[j+k:j+d]),a[j:])

def candidates(p,cap=4000,multi=False):
    c=(0,'','');events=[];by=defaultdict(list);times={}
    for t in range(cap+1):
        q,l,r=c
        if not l or not r:
            events.append((t,c));by[(q,not l,not r)].append((t,c));times[c]=t
        try:c=rawstep(p,c)
        except ValueError:return
    # Adjacent and nearby same-state extreme sections; prefer early entry.
    seen=set()
    for t,c in events:
        q,l,r=c;seq=by[(q,not l,not r)]
        ix=next(i for i,(u,x) in enumerate(seq) if u==t)
        for u,d in seq[ix+1:ix+8]:
            if len(d[1])+len(d[2])<=len(l)+len(r):continue
            for L in (insertions2(l,d[1]) if multi and l else insertions(l,d[1])):
                for R in (insertions2(r,d[2]) if multi and r else insertions(r,d[2])):
                    fam=q,L,R
                    if fam in seen:continue
                    seen.add(fam)
                    third=q,at(L,2),at(R,2)
                    if times.get(third,0)<=u:continue
                    yield t,fam,u-t,times[third]-u

def discover(p,cap=4000,limit=150,multi=False):
    for i,(entry,fam,dt0,dt1) in enumerate(candidates(p,cap,multi)):
        if i>=limit:return None
        result=trace_symbolic(p,fam)
        if result:
            steps,a,b=result
            if b<=0:continue # positivity must hold at n=0
            return entry,fam,steps,a,b
    return None

def bits(s):return '['+','.join('true' if x=='1' else 'false' for x in s)+']'
def expr(w):
    if not w:return '[]'
    return '++'.join(f'rep {bits(s)} n' if r else bits(s) for s,r in w)
def zexpr(c):return f'⟨{c[0]},{expr(c[1])},{expr(c[2])}⟩'
SIMP='List.append_assoc,List.cons_append,List.nil_append,List.append_nil'

def emit(p,mod,result):
    entry,fam,steps,a,b=result;ns='BB6.Agent24'+mod
    lines=['import SweepPumping','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {ns}', 'open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper',base.table('table',p),f'def phase (n : Nat) : Z0 := {zexpr(fam)}','']
    for i,s in enumerate(steps):
        if not isinstance(s,Sweep):continue
        lp,rp,I,O=map(bits,(s.lp,s.rp,s.I,s.O));q=s.q;k=s.k
        src=f'⟨{q},{lp}++{I}++L,{rp}++R⟩' if s.left else f'⟨{q},{lp}++L,{rp}++{I}++R⟩'
        dst=f'⟨{q},{lp}++L,{rp}++{O}++R⟩' if s.left else f'⟨{q},{lp}++{O}++L,{rp}++R⟩'
        lines.append(f'private theorem packet{i} (L R : List Bool) : run0 table {k} {src} = some {dst} := by rfl')
    lines.extend([f'theorem entry : run0 table {entry} ⟨0,[],[]⟩ = some (phase 0) := by rfl',f'theorem growth (n : Nat) : run0 table ({a}*n+{b}) (phase n) = some (phase (n+1)) := by'])
    costs=[]
    for i,s in enumerate(steps):
        if isinstance(s,Finite):
            cost=str(s.k);proof='rfl'
        elif isinstance(s,Sweep):
            cost=f'{s.k}*n';lp,rp,I,O=map(bits,(s.lp,s.rp,s.I,s.O));direction='L' if s.left else 'R'
            proof=f'\n    simpa only [{SIMP}] using\n      sweep{direction} table {s.q} {lp} {rp} {I} {O} {s.k} packet{i} n ({expr(s.L)}) ({expr(s.R)})'
        else:
            cost='0';old=expr(s.start[s.side]);new=expr(s.end[s.side]);pre=expr(s.prefix);suf=expr(s.suffix);bbit='true' if s.b=='1' else 'false';P=bits(s.P);orient='' if s.reverse else '.symm'
            proof=f'\n    have he : {old} = {new} := by\n      have h := congrArg (fun t : List Bool => ({pre})++t++({suf})) (rotate {bbit} {P} n){orient}\n      simpa only [{SIMP}] using h\n    rw [he]\n    rfl'
        lines.append(f'  have h{i} : run0 table ({cost}) {zexpr(s.start)} = some {zexpr(s.end)} := by {proof}')
        costs.append(cost)
    h='h0'
    for i in range(1,len(steps)):h=f'join0 ({h}) h{i}'
    lines.append(f'  have H := {h}')
    lines.append(f'  have ht : {"+".join(costs)}={a}*n+{b} := by omega')
    lines.append(f'  simpa only [ht,phase,rep,{SIMP}] using H')
    lines.append(f'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  never_of_growth table phase {entry} (fun n => {a}*n+{b}) entry (fun n => by omega) growth m hm')
    lines.extend(['#print axioms entry','#print axioms growth','#print axioms never',f'end {ns}',''])
    return '\n'.join(lines)

if __name__=='__main__':
    import argparse
    from pathlib import Path
    ap=argparse.ArgumentParser();ap.add_argument('machine');ap.add_argument('module');ap.add_argument('out',type=Path);args=ap.parse_args();p=base.parse(args.machine)
    r=discover(p)
    if not r:raise SystemExit('no recurrence')
    print('entry',r[0],'phase',r[1],'steps',len(r[2]),'cost',r[3:]);args.out.write_text(emit(p,args.module,r),encoding='utf-8')
