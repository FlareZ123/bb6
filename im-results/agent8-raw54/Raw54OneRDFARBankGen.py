#!/usr/bin/env python3
"""Recheck literal 440-FAR ledger as composable weighted key shards.
Usage: python Raw54OneRDFARBankGen.py master.tsv OUTPUT_DIR [shard_size]
Discovery and mask saturation are untrusted; Lean checks each certificate.
"""
from pathlib import Path
import sys
B=100000

def codes(s):
    s=s.replace('_',''); assert len(s)==36
    return [24 if t=='---' else 12*int(t[0])+6*(t[1]=='R')+ord(t[2])-65 for t in (s[i:i+3] for i in range(0,36,3))]

def partial(c):
    return 'fromKey ['+','.join('none' if a==24 else f'some (some ⟨{str(a>=12).lower()},{str(a%12>=6).lower()},{a%6}⟩)' for a in c)+']'

def masks(c,raw,rev):
    d=len(raw)//2
    assert len(raw)==2*d and raw[0]==0 and all(0<=j<d for j in raw)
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

def emit(ledger,out,size=16):
    rows=[line.split('\t') for line in ledger.read_text().splitlines() if line]
    assert len(rows)==440 and len({r[0] for r in rows})==440
    out.mkdir(parents=True,exist_ok=True)
    ns='BB6.Agent8Raw54.OneRDFARBank'
    common='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\n'
    opened='open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent8Raw54.OneRDGraft\n'
    names=[]
    for start in range(0,len(rows),size):
        name=f'Raw54OneRDFARBankPart{start//size:02d}'; names.append(name)
        lines=['import Raw54OneRDGraft\n',common,f'namespace {ns}.{name}\n',opened]; ids=[]
        for i,(s,rev,d,raw,*_) in enumerate(rows[start:start+size],start):
            c=codes(s); rev=bool(int(rev)); d=int(d); raw=[int(x,36) for x in raw]; assert len(raw)==2*d
            r0,r1,z=masks(c,raw,rev); rev=str(rev).lower(); ids.append(i)
            lines += [f'-- {s}\ndef p{i} : PartialMachine := {partial(c)}\n',f'def c{i} : FAR.Data {d} := ⟨0,{raw},{r0},{r1},{z}⟩\n',f'theorem check{i} : c{i}.fastValid (if {rev} then reflectPartial p{i} else p{i}) = true := by decide +kernel\n',f'theorem cover{i} : Cover (WeightedBound {B}) p{i} :=\n  Cover.leaf p{i} (fun m hm => weighted_never {B} m (farSound p{i} {rev} c{i} check{i} m hm))\n']
        lines += ['def keys : List (List (Option Transition)) := ['+','.join(f'key p{i}' for i in ids)+']\n',f'theorem covered : CoveredKeys {B} keys :=\n  '+''.join(f'consCovered cover{i} (' for i in ids)+f'emptyCovered {B}'+')'*len(ids)+'\n','#print axioms covered\n',f'end {ns}.{name}\n']
        (out/(name+'.lean')).write_text(''.join(lines))
    lines=[''.join(f'import {n}\n' for n in names),common,f'namespace {ns}\n',opened]
    lines += ['def keys : List (List (Option Transition)) := '+' ++ '.join(n+'.keys' for n in names)+'\n',f'theorem covered : CoveredKeys {B} keys := by\n  unfold keys\n  repeat apply appendCovered\n  all_goals first | '+' | '.join(f'exact {n}.covered' for n in names)+'\n','theorem count : keys.length = 440 := by decide +kernel\n#print axioms covered\n',f'end {ns}\n']
    (out/'Raw54OneRDFARBank.lean').write_text(''.join(lines))

if __name__=='__main__':
    emit(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 16)
