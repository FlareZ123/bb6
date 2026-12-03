"""Discover growth only for the frozen unresolved B4 rows, using shared research code.
Candidates are not proof until replayed and compiled by the original Lean gate.
"""
import json, sys, time, concurrent.futures
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path[:0]=[str(D.parent/'agent46-raw13-cut'),str(D.parent/'agent47-raw114-cut'),str(D.parent/'agent31-three-hole-tnf')]
import autoword as aw
import multi_sweep as ms
import generate_sweeps as pump
import importlib.util
sp=importlib.util.spec_from_file_location('emitter',D/'emit-multisweep.py')
em=importlib.util.module_from_spec(sp);sys.modules[sp.name]=em;sp.loader.exec_module(em)
def encode(p):
    return ''.join('---' if v in (0,25) else str(((v-1)>>1)&1)+('R' if (v-1)&1 else 'L')+chr(65+((v-1)>>2)) for v in p)
def parts(w):
    out=[]
    while w.block:
        if w.pre:out.append(w.pre)
        out.append([w.block])
        w=w.post
    if w.pre:out.append(w.pre)
    return out
def from_aw(i,p,r):
    entry,f,(inc,path,cost),_=r
    if inc!=1:return None
    acts=[]
    for _,_,o in path:
        if o is None:
            if acts and isinstance(acts[-1],int):acts[-1]+=1
            else:acts.append(1)
        else:
            d,lp,rp,I,O,k,L,R=o
            acts.append([d,len(rp),len(lp),O,k] if d=='L' else [d,len(rp),len(lp),O,k])
    # In autoword.sweeps lp always denotes destination prefix and rp source.
    row=[i,p,entry,f.q,parts(f.l),parts(f.r),acts]
    em.emit_row(row,False)
    return row
def from_ms(i,p,ans):
    t,st,target,(hist,last)=ans
    def w(x):return [z if isinstance(z,str) else [z.word] for z in x.parts]
    acts=[]
    for x in hist:
        if x[0]=='step':
            if acts and isinstance(acts[-1],int):acts[-1]+=1
            else:acts.append(1)
        else:
            _,_,_,k,d,I,O,pre,op,_,_=x
            acts.append([d,len(pre),len(op),O,k])
    row=[i,p,t,st.q,w(st.l),w(st.r),acts]
    em.emit_row(row,False)
    return row
def solve(item):
    i,p=item;t=encode(p);start=time.monotonic()
    try:
        r=aw.infer(t,budget=22,maxsteps=400,maxsweeps=20,maxinc=1,max_sweep_steps=240)
        if r and r[0]=='hole':return dict(index=i,table=p,kind='last',step=r[1])
        if r:
            try:
                row=from_aw(i,p,r)
                if row:return dict(index=i,table=p,kind='sweep',recipe=row)
            except Exception as e:print(i,'autoword replay rejected',repr(e),flush=True)
        ans=ms.discover(pump.parse(t),limit=12000)
        if ans:
            row=from_ms(i,p,ans)
            return dict(index=i,table=p,kind='sweep',recipe=row)
    except Exception as e:print(i,'discovery error',repr(e),flush=True)
    return dict(index=i,table=p,kind='open')
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='e2b4':
        rows=json.loads((D/'e2b4-stage2.json').read_text())['unknown']
        jobs=[(i,p) for i,p in enumerate(rows) if i not in (1,3,10,11,12,15,16)]
        results=[]
        with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
            for fut in concurrent.futures.as_completed([ex.submit(solve,x) for x in jobs]):
                r=fut.result();results.append(r)
                print(r['index'],r['kind'],flush=True)
                (D/'e2b4-growth.json').write_text(json.dumps(sorted(results,key=lambda x:x['index']),separators=(',',':'))+'\n')
        sys.exit(0)
    b=int(sys.argv[1]) if len(sys.argv)>1 else 4
    assert b in (2,4,24)
    rows=json.loads((D/f'e4b{b}-stage2.json').read_text())['unresolved']
    assert len(rows)=={2:9,4:26,24:49}[b]
    jobs=list(enumerate(rows))
    if b==24:
        late=json.loads((D/'e4b24-late.json').read_text())
        jobs=[(r['index'],r['table']) for r in late if r['kind']=='open']
    results=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
        for fut in concurrent.futures.as_completed([ex.submit(solve,x) for x in jobs]):
            r=fut.result();results.append(r)
            print(r['index'],r['kind'],flush=True)
            (D/f'e4b{b}-growth.json').write_text(json.dumps(sorted(results,key=lambda x:x['index']),separators=(',',':'))+'\n')
