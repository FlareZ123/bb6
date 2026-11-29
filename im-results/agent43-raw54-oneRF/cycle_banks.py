"""Untrusted chunk generator for translated-cycle certificates. Lean checks every literal trace and composition."""
from pathlib import Path
from cycle_chunks import codes,bits

HEADER='''set_option maxRecDepth 100000
set_option maxHeartbeats 0
open BB6Coverage BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit BB6.Agent43.Raw54RootOneRFChunk
'''
def emit(name,t,e,k,r,b,chunk=128,bank=32):
 cs=codes(t);q=h=0;l=[];rr=[];c=[(0,q,h,l,rr)];rstr=str(bool(r)).lower()
 for n in range(e+k):
  if n>=e:assert h>=b if r else h<=b
  a=cs[2*q+(l[0] if l else 0)];assert a<24
  w=(a//2)%2;q=a//4
  if a%2:h+=1;l=[rr[0] if rr else 0,w]+l[1:];rr=rr[1:]
  else:h-=1;l=l[1:];rr=[w]+rr
  j=n+1
  if j==e or j==e+k or (j<e and j%chunk==0) or (j>e and (j-e)%chunk==0):c.append((j,q,h,l,rr))
 ei=next(i for i,x in enumerate(c) if x[0]==e);last=len(c)-1
 ns='BB6.Agent43.Raw54RootOneRF.'+name
 def save(mod,src):Path(mod+'.lean').write_text('\n'.join(src)+'\n')
 def cfg(i,private=True):
  tt,qq,hh,ll,rr=c[i];return f'{"private " if private else ""}def c{i} : Z := ⟨{qq}, {hh}, {bits(ll)}, {bits(rr)}⟩'
 def join(src,segments,window,pre='private '):
  if len(segments)==1:return segments[0]
  j=len(segments)//2;a,m,x=join(src,segments[:j],window,pre);m2,z,y=join(src,segments[j:],window,pre);assert m==m2
  n1=c[m][0]-c[a][0];n2=c[z][0]-c[m][0];nm=f'j{a}_{z}';run=f'zipWindow table {rstr} ({b})' if window else 'zrun table'
  op=f'@window_join table {rstr} ({b})' if window else '@BB6Coverage.Agent50Zipper.join table'
  src.append(f'{pre}theorem {nm} : {run} ({n1}+{n2}) c{a} = some c{z} := {op} {n1} {n2} c{a} c{m} c{z} {x} {y}')
  return a,z,nm
 tab=name+'Table';bounds=sorted(set([0,ei,last]+list(range(0,ei,bank))+list(range(ei,last,bank))))
 save(tab,['import Raw54RootOneRFChunk',HEADER,f'namespace {ns}',f'def table : PartialMachine := FAR.fromCodes {cs}',*(cfg(i,private=False) for i in bounds),f'end {ns}'])
 tail=name+'Tail';save(tail,[f'import {tab}',HEADER,f'namespace {ns}',f'theorem tail_exact : zipTailEq {rstr} ({b}) c{ei} c{last} = true := by decide',f'end {ns}'])
 modules=[tab,tail];segments=[[],[]]
 for w,(a0,z0) in enumerate([(0,ei),(ei,last)]):
  for a in range(a0,z0,bank):
   z=min(a+bank,z0);mod=name+f'Bank{a:04d}';bn=f'B{a:04d}';modules.append(mod);run=f'zipWindow table {rstr} ({b})' if w else 'zrun table'
   src=[f'import {tab}',HEADER,f'namespace {ns}.{bn}']
   for i in range(a+1,z):src.append(cfg(i))
   ss=[]
   for i in range(a,z):
    dt=c[i+1][0]-c[i][0];src.append(f'private theorem s{i} : {run} {dt} c{i} = some c{i+1} := by rfl');ss.append((i,i+1,f's{i}'))
   _,_,jn=join(src,ss,w);dt=c[z][0]-c[a][0];src.append(f'theorem segment : {run} {dt} c{a} = some c{z} := {jn}');src.append(f'end {ns}.{bn}');save(mod,src);segments[w].append((a,z,f'{bn}.segment'))
 src=['import CycleJoinExact',*(f'import {m}' for m in modules[1:]),HEADER,f'namespace {ns}'];boundaries=sorted(set(i for ss in segments for a,z,_ in ss for i in (a,z)))
 names=[]
 for w,ss in enumerate(segments):names.append(join(src,ss,w)[2] if ss else 'rfl')
 src.extend([f'theorem run_exact : zrun table {e} start = some c{ei} := {names[0]}',f'theorem window_exact : zipWindow table {rstr} ({b}) {k} c{ei} = some c{last} := {names[1]}',f'theorem cycle_exact : zipCycle table {e} {k} {rstr} ({b}) = true  := cycle_from_exact table {e} {k} {rstr} ({b}) c{ei} c{last} run_exact window_exact tail_exact',f'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := zipCycle_sound table {e} {k} {rstr} ({b}) (by decide) cycle_exact m hm','#print axioms never',f'end {ns}']);save(name,src);modules.append(name);print(' '.join(modules))
if __name__=='__main__':
 import sys
 for line in Path('hard2.tsv').read_text().splitlines():
  t,cut,ty,n,s,e,k,r,b=line.split()
  if int(ty)==2 and int(e)+int(k)>10000:
   emit('Raw54RootOneRFCycle'+t[-3:],t,int(e),int(k),int(r),int(b))
