#!/usr/bin/env python3
"""Translate finite crossing-history data into independently kernel-checked Lean.
No claim about the discovered languages, products or crossing schedules is trusted.
Usage: python3 generate_crossing_lean.py CERT OUTPUT
"""
import base64
import gzip
import json
import sys
from collections import deque
from pathlib import Path


def load(path):
    data = Path(path).read_bytes()
    if str(path).endswith('.gz.b64'):
        data = gzip.decompress(base64.b64decode(data))
    return json.loads(data)


def b(x): return 'true' if x else 'false'
def opt(x): return 'none' if x < 0 else f'some {x}'
def seq(xs): return '[' + ','.join(xs) + ']'
def word(xs): return seq(map(b,xs))
def hist(xs):
    assert len(xs) % 2 == 0
    return seq(f'({a},{c})' for a,c in zip(xs[::2],xs[1::2]))


def step(d,q,x): return d[0][q][x] if q >= 0 else -1


def products(d,nxt,es,start):
    def post(s,x): return tuple(dict.fromkeys(t for a,b,y,t in es if a in s and b == x))
    root = (0,(start,))
    dr = [root]; seen = {root}
    for q,s in dr:
        for x in (0,1):
            t = step(d,q,x)
            if t >= 0:
                r = (t,post(s,x))
                if r not in seen: seen.add(r);dr.append(r)
    root = (0,step(nxt,0,0),start)
    ir = [root]; seen = {root}
    for q,o,a in ir:
        for l,x,y,t in es:
            if l != a: continue
            u = step(d,q,x)
            if u < 0: continue
            r = (u,step(nxt,o,y),t)
            if r not in seen: seen.add(r);ir.append(r)
    return dr,ir


def generate(c):
    mid = c['id']; P = c['period']; ls = c['languages']; raw = c['edges']
    assert P == len(ls) == len(raw)
    source = ['import A38CrossingSparse', '', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0',
              f'namespace BB6Coverage.Agent38Crossing.Raw44Cross{mid}',
              'open BB6Coverage Agent50Zipper Agent38Crossing', '',
              'def table : PartialMachine := fun s => match s.1.val,s.2 with']
    t = c['table'].replace('_','')
    assert len(t)==36
    for i in range(12):
        a = t[3*i:3*i+3]
        if a != '---': source.append(f'  | {i//2},{b(i%2)} => some (some ⟨{b(int(a[0]))},{b(a[1]=="R")},{ord(a[2])-65}⟩)')
    source.append('  | _,_ => none')
    for i,d in enumerate(ls):
        source.append(f'def d{i} : DFA := ⟨#'+seq(f'({opt(a)},{opt(c)})' for a,c in d[0])+','+seq(map(str,d[1]))+'⟩')
    for i,rows in enumerate(raw):
        nxt = (i+1)%P
        hs = [(),(1,1)]
        for l,x,y,r in rows:
            for h in (tuple(l),tuple(r)):
                if h not in hs: hs.append(h)
        ids = {h:j for j,h in enumerate(hs)}
        es = [(ids[tuple(l)],x,y,ids[tuple(r)]) for l,x,y,r in rows]
        dr,ir = products(ls[i],ls[nxt],es,1)
        di = {r:j for j,r in enumerate(dr)}
        ii = {r:j for j,r in enumerate(ir)}
        def post(s,x): return tuple(dict.fromkeys(t for a,b,y,t in es if a in s and b == x))
        dl = [tuple(di[(step(ls[i],q,x),post(s,x))] if step(ls[i],q,x)>=0 else 0 for x in (0,1)) for q,s in dr]
        buckets = [[e for e in es if e[0]==a] for a in range(len(hs))]
        il = [[(e,ii[(step(ls[i],q,e[1]),step(ls[nxt],o,e[2]),e[3])] if step(ls[i],q,e[1])>=0 else 0) for e in buckets[a]] for q,o,a in ir]
        def edge(e):
            a,x,y,t=e; return f"⟨{a},{b(x)},{b(y)},{t}⟩"
        source.extend(['', f'-- Phase {i}: {len(hs)} histories, {len(dr)} domain rows, {len(ir)} image rows.',
            f'def hs{i} : Array H := #'+seq(hist(h) for h in hs),
            f'def h{i} (j : Nat) : H := hs{i}.getD j []',
            f'def e{i} : List Edge := '+seq(f'⟨{a},{b(x)},{b(y)},{t}⟩' for a,x,y,t in es),
            f'def dr{i} : Array DRow := #'+seq(f'({q},{seq(map(str,s))})' for q,s in dr),
            f'def ir{i} : Array IRow := #'+seq(f'({q},{opt(o)},{a})' for q,o,a in ir),
            f'def dl{i} : Array (Nat × Nat) := #'+seq(f'({a},{b})' for a,b in dl),
            f'def buckets{i} : Array (List Edge) := #'+seq(seq(edge(e) for e in l) for l in buckets),
            f'def il{i} : Array (List (Edge × Nat)) := #'+seq(seq(f'({edge(e)},{k})' for e,k in l) for l in il),
            f'theorem bucket{i} : bucketOK e{i} buckets{i} = true := by decide +kernel',
            f'theorem local{i} : e{i}.all (fun e : Edge => localCheck table e.x e.y (h{i} e.src) (h{i} e.dst)) = true := by decide +kernel',
            f'theorem domain{i} : domainIndexedOK d{i} e{i} (zeroReach e{i} 0 {len(hs)}) dr{i} dl{i} = true := by decide +kernel',
            f'theorem image{i} : sparseImageOK d{i} d{nxt} buckets{i} 0 ir{i} il{i} = true := by decide +kernel',
            f'def cert{i} : Certificate d{i} d{nxt} table where',
            f'  edges := e{i}', f'  hist := h{i}', '  start := 1','  last := 0',f'  depth := {len(hs)}',
            f'  domainRows := dr{i}.toList', f'  imageRows := ir{i}.toList', '  startHist := rfl','  lastHist := rfl',
            f'  localOK := allLocal_sound local{i}', '  padOK := by decide +kernel', f'  domainOK := domainIndexed_sound domain{i}',
            '  domainStart := by', '    change (0,[1]) ∈ (0,[1]) :: _', '    exact List.mem_cons_self',f'  imageOK := sparseImage_sound bucket{i} image{i}','  imageStart := by', f'    change (0,{opt(step(ls[nxt],0,0))},1) ∈ (0,{opt(step(ls[nxt],0,0))},1) :: _', '    exact List.mem_cons_self'])
    source += ['', 'def good (c : Config) : Prop :=', '  ∃ i : Int, ∃ w : W, c = embed (frontier i w) ∧ ('+' ∨ '.join(f'd{j}.accepts w' for j in range(P))+')',
        'theorem closed (m : Machine) (hm : compatible table m) (c : Config) (hc : good c) :',
        '    ∃ n d, 0 < n ∧ good d ∧ run m n c = some d := by',
        '  obtain ⟨i,w,rfl,hw⟩ := hc', '  rcases hw with '+' | '.join(f'h{j}' for j in range(P))]
    for i in range(P):
        j=(i+1)%P
        inj = 'Or.inr ('*j + ('Or.inl hv' if j<P-1 else 'hv') + ')' * j
        source.extend([f'  · obtain ⟨n,v,hn,hv,hr⟩ := cert{i}.next hm i w h{i}', f'    exact ⟨n,_,hn,⟨i-1,v,rfl,{inj}⟩,hr⟩'])
    steps,w=c['roots'][0]
    # Explicitly simulate the exact zipper lists (including redundant zeros).
    q,h,l,r=0,0,[],[]
    for _ in range(steps):
        a=t[6*q+3*(l[0] if l else 0):6*q+3*(l[0] if l else 0)+3]
        assert a!='---'
        y,dr,z=int(a[0]),a[1],ord(a[2])-65
        if dr=='R': q,h,l,r=z,h+1,[r[0] if r else 0,y]+l[1:],r[1:]
        else: q,h,l,r=z,h-1,l[1:],[y]+r
    source += ['',f'def startZ : Z := ⟨0,0,[],[]⟩',f'def entryZ : Z := ⟨{q},{h},{word(l)},{word(r)}⟩',
        f'def rootWord : W := {word(w)}',
        f'theorem entryTrace : zrun table {steps} startZ = some entryZ := by decide +kernel',
        'theorem entryBlank : embed startZ = blank := by',
        '  unfold embed startZ blank', '  congr 1', '  funext j', '  simp [atCell]',
        f'theorem entryFrontier : embed entryZ = embed (frontier ({h}) rootWord) := by',
        '  unfold embed entryZ frontier rootWord', '  congr 1', '  funext j', '  simp only [atCell]',
        '  split', f'  · cases (({h} : Int)-j).toNat <;> rfl', '  · rfl',
        'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by',
        f'  have hfirst := zrun_sound table m hm {steps} startZ entryZ entryTrace',
        '  rw [entryBlank,entryFrontier] at hfirst',
        f'  exact never_of_returns m good {steps} _ hfirst ⟨{h},rootWord,rfl,Or.inl (by unfold DFA.accepts; decide +kernel)⟩ (closed m hm)',
        '#print axioms never',f'end BB6Coverage.Agent38Crossing.Raw44Cross{mid}']
    return ('\n'.join(source)+'\n').replace('\ndef ','\nnoncomputable def ')

def split_modules(c, out):
    mid=c['id']; p=c['period']; stem=f'Raw44Cross{mid}'
    src=generate(c); first=src.index('-- Phase 0'); last=src.index('noncomputable def good')
    closing=f'end BB6Coverage.Agent38Crossing.{stem}\n'
    head=src[:first]+closing
    (out/(stem+'Data.lean')).write_text(head)
    header=f'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace BB6Coverage.Agent38Crossing.{stem}\nopen BB6Coverage Agent50Zipper Agent38Crossing\n'
    for i in range(p):
        begin=src.index(f'-- Phase {i}')
        end=src.index(f'-- Phase {i+1}') if i+1<p else last
        (out/(stem+f'P{i}.lean')).write_text(f'import {stem}Data\n'+header+src[begin:end]+closing)
    (out/('A38'+stem+'.lean')).write_text(''.join(f'import {stem}P{i}\n' for i in range(p))+header+src[last:])

if __name__=='__main__':
    c=load(sys.argv[1]); out=Path(sys.argv[2])
    if out.suffix=='.lean': out.write_text(generate(c))
    else:
        out.mkdir(parents=True,exist_ok=True)
        split_modules(c,out)
