#!/usr/bin/env python3
"""Emit bounded-size exact zipper checks for 43 historical lasso records.
Usage: python Raw54OneRDLassoGen.py lasso.tsv OUTPUT_DIR [chunk_steps]
No trace produced here is trusted: all chunks and final criteria are checked.
"""
import json
from itertools import groupby
from pathlib import Path
import sys
from Raw54OneRDFARBankGen import codes, partial
B=100000

def advance(c,z):
    q,h,l,r=z
    a=c[2*q+(l[0] if l else 0)]
    assert a<24
    w=a//12; q=a%6
    if a%12>=6: return q,h+1,[r[0] if r else 0,w]+l[1:],r[1:]
    return q,h-1,l[1:],[w]+r

def bits(v):
    terms=[]
    for b,g in groupby(v):
        n=sum(1 for _ in g); s=str(bool(b)).lower()
        terms.append(f'List.replicate {n} {s}' if n>3 else '['+','.join([s]*n)+']')
    return ' ++ '.join(terms) or '[]'

def lit(z):
    q,h,l,r=z
    return f'⟨{q},{h},({bits(l)}),({bits(r)})⟩'

def emit(ledger,out,size=256):
    rows=[]
    for line in ledger.read_text().splitlines():
        t,s=line.split('\t'); data=json.loads(s)
        if data[0]!='open': rows.append((t,data))
    assert len(rows)==43
    out.mkdir(parents=True,exist_ok=True)
    ns='BB6.Agent8Raw54.OneRDLassoBank'; names=[]
    common='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option autoImplicit false\n'
    opens='open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit\nopen BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.OneRDChunk\n'
    for i,(t,data) in enumerate(rows):
        c=codes(t); name=f'Raw54OneRDLassoChunk{i:02d}'; names.append(name)
        lines=['import Raw54OneRDChunk\n',common,f'namespace {ns}.{name}\n',opens,f'-- {t}: {data}\ndef p : PartialMachine := {partial(c)}\n']
        z=(0,0,[],[]); prev='start'
        def chunks(n,tag,window=None):
            nonlocal z,prev
            done=0; origin=prev; acc=None; j=0
            if n==0:
                fn='zrun p' if window is None else f'zipWindow p {window[0]} ({window[1]})'
                lines.append(f'theorem {tag} : {fn} 0 {origin} = some {origin} := rfl\n')
                return
            while done<n:
                k=min(size,n-done); j+=1; v=f'{tag}Z{j}'; step=f'{tag}Step{j}'; total=f'{tag}Run{j}'
                for _ in range(k):
                    if window:
                        right,bound=window; assert (z[1]>=bound if right=='true' else z[1]<=bound)
                    z=advance(c,z)
                fn='zrun p' if window is None else f'zipWindow p {window[0]} ({window[1]})'
                lines.append(f'def {v} : Z := {lit(z)}\n')
                lines.append(f'theorem {step} : {fn} {k} {prev} = some {v} := by decide +kernel\n')
                if acc is None: lines.append(f'theorem {total} : {fn} {k} {origin} = some {v} := {step}\n')
                else:
                    join='BB6Coverage.Agent50Zipper.join' if window is None else 'window_join'
                    lines.append(f'theorem {total} : {fn} {done+k} {origin} = some {v} := by\n  have h := {join} {acc} {step}\n  simpa only [show {done}+{k} = {done+k} by decide] using h\n')
                prev=v; done+=k; acc=total
            lines.append(f'theorem {tag} : {fn} {n} {origin} = some {prev} := {acc}\n')
        if data[0]=='cycle':
            _,e,k,r,b=data; chunks(e,'entry'); entryz=prev; r=str(r).lower()
            chunks(k,'period',(r,b))
            lines.append(f'theorem tail : zipTailEq {r} ({b}) {entryz} {prev} = true := by decide +kernel\n')
            lines.append(f'theorem cover : Cover (WeightedBound {B}) p := chunkCycle (by decide) entry period tail {B}\n')
        elif data[0]=='lastCandidate':
            _,n,s=data; chunks(n,'entry'); slot=f'({s//2},{str(bool(s%2)).lower()})'; assert c[s]==24
            assert 2*z[0]+(z[2][0] if z[2] else 0)==s
            lines.append(f'def s : Slot := {slot}\n')
            lines.append('theorem hno : weightedTNFNoAssignedHalt p := by\n  intro s\n  rcases s with ⟨q,b⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel\n')
            lines.append(f'theorem cover : Cover (WeightedBound {B}) p := chunkLast (s := s) entry (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hno\n')
        else: raise ValueError(data)
        lines.append(f'#print axioms cover\nend {ns}.{name}\n'); (out/(name+'.lean')).write_text(''.join(lines))
    lines=[''.join(f'import {n}\n' for n in names),common,f'namespace {ns}\n',opens]
    lines += ['def keys : List (List (Option Transition)) := ['+','.join(f'key {n}.p' for n in names)+']\n',f'theorem covered : CoveredKeys {B} keys :=\n  '+''.join(f'consCovered {n}.cover (' for n in names)+f'emptyCovered {B}'+')'*len(names)+'\n','theorem count : keys.length = 43 := by decide +kernel\n#print axioms covered\n',f'end {ns}\n']
    (out/'Raw54OneRDLassoBank.lean').write_text(''.join(lines))

if __name__=='__main__': emit(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 256)
