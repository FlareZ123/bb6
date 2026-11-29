#!/usr/bin/env python3
"""Emit independently saturated FAR witnesses and Lean sparse-envelope checks.
Input TSV: machine, orientation, dimension, DFA digits, optional discovery columns.
Each module is self-contained except for repository proof primitives.
"""
import sys
from pathlib import Path

def codes(s):
    s=s.replace('_',''); assert len(s)==36
    return [24 if t=='---' else 12*int(t[0])+6*(t[1]=='R')+ord(t[2])-65 for t in (s[i:i+3] for i in range(0,36,3))]
def partial(c):
    return 'fromKey ['+','.join('none' if a==24 else f'some (some ⟨{str(a>=12).lower()},{str(a%12>=6).lower()},{a%6}⟩)' for a in c)+']'
def masks(c,raw,rev):
    d=len(raw)//2; assert len(raw)==2*d and raw[0]==0 and all(0<=j<d for j in raw)
    n=6*d+1; halt=n-1; r=[[0]*n for _ in range(2)]
    r[0][halt]=r[1][halt]=1<<halt; rules=[]
    for l in range(d):
        for q in range(6):
            for a in range(2):
                v=c[2*q+a]; i=6*l+q
                if v==24: r[a][i]=1<<halt
                else:
                    w=v//12; right=v%12>=6; dest=v%6
                    if right!=rev: r[a][i]=1<<(6*raw[2*l+w]+dest)
                    else:
                        for j in range(d):
                            for b in range(2):
                                if raw[2*j+b]==l: rules.append((a,i,b,6*j+dest,w))
    while True:
        change=False
        for a,i,b,j,w in rules:
            bits=r[b][j]; v=r[a][i]
            while bits:
                t=bits&-bits; bits-=t; v|=r[w][t.bit_length()-1]
            if v!=r[a][i]: r[a][i]=v; change=True
        if not change: break
    z=1<<halt
    while True:
        new=z
        for j in range(n):
            if r[0][j]&z: new|=1<<j
        if z==new: break
        z=new
    assert not z&1
    return r[0],r[1],z

def emit(ledger,out,size,stem):
    rs={}
    for line in ledger.read_text().splitlines():
        s,rev,d,raw,*_=line.split('\t'); rs.setdefault(s,(bool(int(rev)),int(d),[int(x,36) for x in raw]))
    out.mkdir(parents=True,exist_ok=True)
    common='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\n'
    opened='open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.FARChoice BB6.Agent8Raw54.FARSparse\n'
    items=list(rs.items())
    for start in range(0,len(items),size):
        mod=f'{stem}{start//size:04d}'; ns=f'BB6.Agent8Raw54.{mod}'; lines=['import Raw54FARSparse\n',common,f'namespace {ns}\n',opened]; ids=[]
        for i,(s,(rev,d,raw)) in enumerate(items[start:start+size],start):
            c=codes(s); assert len(raw)==2*d; r0,r1,z=masks(c,raw,rev); ids.append(i)
            # Exact one-table envelope with its independently recomputed least rows.
            oriented=[a if a==24 or not rev else a+6 if a%12<6 else a-6 for a in c]
            allowed=[1<<a for a in oriented]
            rows=lambda r:[[j for j in range(v.bit_length()) if v>>j&1] for v in r]
            lines += [f'-- {s}\ndef p{i} : PartialMachine := {partial(c)}\n',f'def env{i} : Envelope := ⟨{str(rev).lower()},{d},⟨0,{raw},{r0},{r1},{z}⟩,{allowed}⟩\n',f'def rows{i} : SparseRows := ⟨{rows(r0)},{rows(r1)}⟩\n',f'theorem chk{i} : env{i}.check = true := sparseEnvelopeCheck_sound env{i} rows{i} (by decide +kernel)\n',f'theorem cover{i} (B : Nat) : Cover (WeightedBound B) p{i} := Cover.leaf p{i} (fun m hm => weighted_never B m (env{i}.never chk{i} p{i} (by decide +kernel) m hm))\n']
        lines += ['def keys : List (List (Option Transition)) := ['+','.join(f'key p{i}' for i in ids)+']\n',f'theorem covered (B : Nat) : CoveredKeys B keys :=\n  '+''.join(f'consCovered (cover{i} B) (' for i in ids)+'emptyCovered B'+')'*len(ids)+'\n','#print axioms covered\n',f'end {ns}\n']
        (out/(mod+'.lean')).write_text(''.join(lines))
    print('tables',len(items),'modules',(len(items)+size-1)//size)
if __name__=='__main__':emit(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
