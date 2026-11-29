#!/usr/bin/env python3
"""Reconstruct the frozen 1053-row discovery ledger; every output needs Lean replay."""
import base64,gzip,hashlib,itertools,json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'symbolic-bank'))
import synth
src,inp,out=map(Path,sys.argv[1:4]);out.mkdir(parents=True,exist_ok=True)
raw=gzip.decompress(base64.b64decode(src.read_text())); assert hashlib.sha256(raw).hexdigest()=='3d5adac4f496f0fcc124e776ef52d7fb4db9b7d19a78ea57d3f0c0260b503fd9'
assert hashlib.sha256(inp.read_bytes()).hexdigest()=='50749883af35a78bff4bfde6c0334f1df9d0642c1fdd9cafc971fb3baae24d7c'
roster=inp.read_text().splitlines(); assert len(roster)==1053
kinds=raw[:1053];F=[i for i,k in enumerate(kinds) if k==0];W=[i for i,k in enumerate(kinds) if k==1];S=[i for i,k in enumerate(kinds) if k==2];C=[i for i,k in enumerate(kinds) if k==3];assert list(map(len,(F,W,S,C)))==[324,660,63,6]
p=1053;fi=raw[p:p+324];p+=324
cols=[]
for _ in range(3):
 a=raw[p:p+660];b=raw[p+660:p+1320];p+=1320;cols.append([x+(y<<8) for x,y in zip(a,b)])
params=raw[p:p+8*63];p+=8*63
bank,deep=json.loads(raw[p:])
with (out/'far.tsv').open('w') as f:
 for i,j in zip(F,fi):
  a=bank[j];print(roster[i],a[0],(len(a)-1)//2,a[1:],sep='\t',file=f)
with (out/'stack.tsv').open('w') as f,(out/'block.tsv').open('w') as g:
 for j,i in enumerate(S):
  l=list(params[8*j:8*j+4]);r=list(params[8*j+4:8*j+8]);dest=f if l[0]==r[0]==1 else g
  if dest is f:l=l[1:];r=r[1:]
  print(roster[i],','.join(map(str,l)),','.join(map(str,r)),0,sep='\t',file=dest)
with (out/'deep.tsv').open('w') as f:
 for i,r in zip(C,deep):print(roster[i],json.dumps(r,separators=(',',':')),sep='\t',file=f)
with (out/'sweep.jsonl').open('w') as f:
 for j,i in enumerate(W):
  s=roster[i];t0,base,slope=(col[j] for col in cols);t1=t0+base;t2=t1+base+slope;p=synth.decode(s);z=(0,(),());trace=[z]
  for _ in range(t2):z=synth.step(p,z);assert z is not None;trace.append(z)
  q,l,r=trace[t0];_,l1,r1=trace[t1];_,l2,r2=trace[t2]
  L,R=next(itertools.product(synth.patterns(l,l1,l2,True),synth.patterns(r,r1,r2,True)));initial=q,L,R;phases=synth.Prover(p).prove(initial,t0,t1,t2,trace);assert phases is not None,(i,s)
  print(json.dumps(dict(id=i,table=s,entry=t0,base=base,slope=slope,initial=initial,phases=phases),separators=(',',':')),file=f)
