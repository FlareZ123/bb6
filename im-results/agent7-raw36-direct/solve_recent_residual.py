#!/usr/bin/env python3
"""Search only the exact residual of a pinned recent-transfer artifact."""
import argparse
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
import hashlib, json, pathlib, sys
HERE=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'agent18-raw36-d112-far'))
sys.path.insert(0,str(HERE.parent/'agent7-opaque-tail-pump'))
sys.path.insert(0,str(HERE.parent/'agent7-raw36-b1le'))
from stack_candidates import replay
from emit_periodic import mkpush,blockpush,prefix_blocks,gram_push,check
from emit_trace_learn import load
from detect_pump import search
FAIL=(AssertionError,ValueError,IndexError,MemoryError,ZeroDivisionError)
LEARNED=None
PERIODIC=None

def suffix_dfa(words,k):
    edge=[[-1,-1]]
    for w in sorted(words|{0}):
        q=0
        for j in reversed(range(k)):
            b=(w>>j)&1
            r=edge[q][b]
            if r<0:
                r=len(edge);edge[q][b]=r;edge.append([-1,-1])
            q=r
    fail=[0]*len(edge);work=deque()
    for b in (0,1):
        q=edge[0][b]
        if q<0:edge[0][b]=0
        else:work.append(q)
    while work:
        q=work.popleft()
        for b in (0,1):
            r=edge[q][b]
            if r<0:edge[q][b]=edge[fail[q]][b]
            else:fail[r]=edge[fail[q]][b];work.append(r)
    z=0
    for _ in range(k):z=edge[z][0]
    assert edge[z][0]==z
    ids={z:0};todo=[z];out=[]
    for q in todo:
        for r in edge[q]:
            if r not in ids:ids[r]=len(todo);todo.append(r)
            out.append(ids[r])
    assert out[0]==0
    return out

def simulate(table,maxsteps=200000,K=20):
    p=[table[i:i+3] for i in range(0,36,3)]
    q=a=L=R=0;mask=(1<<K)-1
    ls={0};rs={0}
    for t in range(maxsteps+1):
        mv=p[2*q+a]
        if mv=='---':return t,2*q+a,ls,rs
        if t==maxsteps:break
        w=int(mv[0]);q=ord(mv[2])-65
        if mv[1]=='R':L=2*L+w;a=R&1;R>>=1
        else:R=2*R+w;a=L&1;L>>=1
        ls.add(L&mask);rs.add(R&mask)
    return None,None,ls,rs

def init():
    global LEARNED,PERIODIC
    rows=json.loads(load('learned.json','0da94c68329f654db1b5c0195a670c2ee58031ef716e23dba5667a432c14521a'))
    LEARNED=[]
    for _,_,_,dl,dr in rows:
        for a,b in ((dl,dr),(dr,dl)):
            if (a,b) not in LEARNED:LEARNED.append((a,b))
    specs=json.loads((HERE.parent/'agent18-raw36-d112-far'/'periodic_specs.json').read_text())
    counts=Counter((key=='pump',json.dumps(row[1])) for key,rows in specs.items() for row in rows)
    PERIODIC=[(pump,json.loads(s)) for (pump,s),_ in counts.most_common()]

def verify(p,dl,dr):
    try:
        replay(p,['d',dl,dr])
        return True
    except FAIL:return False

def solve(t):
    p=tuple(t[i:i+3] for i in range(0,36,3))
    for dl,dr in LEARNED:
        if verify(p,dl,dr):return t,['d',dl,dr],'learned-transfer'
    for pump,s in PERIODIC:
        f=mkpush(*s) if pump else (blockpush(*s[1:]) if s[0]=='b' else prefix_blocks(*s[1:]) if s[0]=='pb' else gram_push(*s[1:]))
        try:
            _,dl,dr=check(p,f,f)
            if verify(p,dl,dr):return t,['d',dl,dr],'periodic-transfer'
        except FAIL:pass
    n,slot,L,R=simulate(t)
    if n is not None:return t,['l',n,slot],'late-hole'
    depths=[4,6,7,8,10,12,14,16,18,20]
    def bank(words):
        result={}
        for k in depths:
            vocab={x&((1<<k)-1) for x in words}
            if len(vocab)>3500:break
            d=suffix_dfa(vocab,k)
            if d not in result.values():result[k]=d
        return result
    left,right=bank(L),bank(R)
    pairs=sorted(((i,j) for i in left for j in right),key=lambda x:(max(x),abs(x[0]-x[1]),sum(x)))
    for i,j in pairs:
        dl,dr=left[i],right[j]
        if verify(p,dl,dr):return t,['d',dl,dr],f'adaptive-suffix-{i}-{j}'
    try:
        proof=search(t,max_steps=100000,max_macro_steps=5000,max_snapshots=60000,max_tape_len=2500,max_pre=64,max_insert=128,max_fixed=24)
        if isinstance(proof,dict) and proof.get('block') and 'entry' in proof:
            return t,['pumping',t],'opaque-pump'
    except FAIL:pass
    return t,None,'unresolved'

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('remaining',type=pathlib.Path)
    ap.add_argument('output',type=pathlib.Path)
    ap.add_argument('--workers',type=int,default=2)
    args=ap.parse_args()
    tables=sorted(t.replace('_','') for t in args.remaining.read_text().split())
    assert len(tables)==len(set(tables)) and all(len(t)==36 for t in tables)
    args.output.mkdir(parents=True,exist_ok=True)
    found={};missing=[];counts=Counter()
    with ProcessPoolExecutor(max_workers=args.workers,initializer=init) as ex:
        for t,v,kind in ex.map(solve,tables):
            counts[kind]+=1
            if v is None:missing.append(t)
            else:found[t]=v
            print(t,kind,flush=True)
            (args.output/'residual.json').write_text(json.dumps(found,separators=(',',':'))+'\n')
    (args.output/'remaining.txt').write_text(''.join(t+'\n' for t in missing))
    summary=dict(input=len(tables),found=len(found),remaining=len(missing),methods=dict(counts),input_sha256=hashlib.sha256('\n'.join(tables).encode()).hexdigest())
    (args.output/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary),flush=True)
    return bool(missing)
if __name__=='__main__':raise SystemExit(main())
