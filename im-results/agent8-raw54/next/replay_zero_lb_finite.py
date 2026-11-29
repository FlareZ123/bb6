#!/usr/bin/env python3
"""Replay 20 finite first-hole certificates, using independently checked symbolic transfers."""
import collections,hashlib,json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'symbolic-bank'))
from synth import Prover,decode
from replay_zero_lb_stack import codes
B=2000000
ANCHORS=[(311,1425),(319,1314),(320,1349),(321,1371),(633,1765),(1021,1356),(1046,3174),(1186,2190),(1575,1356),(1722,1603),(1728,1563),(1791,1125),(2426,1241),(2427,4819),(2445,1885),(318,95996),(1041,12985),(2434,8688),(2436,29575),(1632,1434280)]
def name(i):return 'Raw54ZeroLBMacro13' if i==15 else 'Raw54ZeroLBMacro98' if i==19 else f'Raw54ZeroLBFinite{i:04d}'
def partial(c):
 return 'fromKey ['+','.join('none' if x==24 else f'some (some ⟨{str(x//12==1).lower()},{str(x%12>=6).lower()},{x%6}⟩)' for x in c)+']'
def step(c,z):
 q,l,r=z;v=c[2*q+(l&1)];assert v<24
 w=v//12;q=v%6
 if v%12>=6:return q,(r&1)+2*(w+2*(l>>1)),r>>1
 return q,l>>1,w+2*r
def bits(x,n):return tuple('1' if x>>i&1 else '0' for i in range(n))
def pack(s):return sum((b=='1')<<i for i,b in enumerate(s))
def repeat(x,w,k):return x*((1<<(w*k))-1)//((1<<w)-1)
def macro(table,n):
 p=Prover(decode(table));c=codes(table);z=(0,0,0);t=0;origin=z;prim=0;out=[];stats=collections.Counter()
 def flush():
  nonlocal prim,origin
  if prim:out.append(('step',prim,origin,z));prim=0;origin=z
 while t<n:
  q,l,r=z;best=None;cost=32
  for right,x,y in [(False,l,r),(True,r,l)]:
   for i in range(3):
    a=x>>i
    if a.bit_length()<8:continue
    for w in range(1,7):
     v=a&((1<<w)-1);k=1
     hi=max(1,(a.bit_length()+w-1)//w);lo=1
     while lo<hi:
      m=(lo+hi+1)//2
      if a&((1<<(m*w))-1)==repeat(v,w,m):lo=m
      else:hi=m-1
     k=lo
     if k<5:continue
     I=bits(v,w)
     for j in range(3):
      lp,rp=(bits(y,j),bits(x,i)) if right else (bits(x,i),bits(y,j))
      for m,O in p.transfers_for(q,right,lp,rp,I):
       kk=min(k,(n-t)//m)
       if m*kk<=cost:continue
       X=x>>(i+w*kk);Y=y>>j
       destx=(x&((1<<i)-1))+(X<<i)
       desty=(y&((1<<j)-1))+((repeat(pack(O),len(O),kk)+(Y<<(len(O)*kk)))<<j)
       dest=(q,desty,destx) if right else (q,destx,desty)
       L,R=(Y,X) if right else (X,Y)
       cost=m*kk;best=(right,q,lp,rp,I,O,m,kk,L,R,dest)
  if best:
   flush();*spec,dest=best;out.append(('sweep',cost,z,dest,spec));z=dest;t+=cost;origin=z;stats['sweep']+=cost
  else:
   z=step(c,z);t+=1;prim+=1;stats['step']+=1
   if prim>=512:flush()
 flush();assert c[2*z[0]+(z[1]&1)]==24
 print('stats',stats,len(out),'types',len(p.transfers),file=sys.stderr)
 return out

def lit(z):return f'⟨{z[0]},0x{z[1]:x},0x{z[2]:x}⟩'
def lb(x):return '['+','.join(str(b=='1').lower() for b in x)+']'
def combine(seq):
 if len(seq)==1:return seq[0]
 m=len(seq)//2;a,n=combine(seq[:m]);b,k=combine(seq[m:]);return f'(FastStack.joinExact (n := {n}) (k := {k}) (t := {n+k}) (by decide) {a} {b})',n+k
def emit(table,trace,out,name,per=64):
 c=codes(table);slot=c.index(24);assert c.count(24)==1
 ns='BB6.Agent8Raw54.'+name
 header='set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
 opens='open BB6Coverage BB6Coverage.Agent10ZipAudit BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent50TNFPilot BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.FastStack BB6Coverage.SymbolicSweep\n'
 common='import Raw54FastSweep\n'+header+f'namespace {ns}\n'+opens
 transfers={}
 for a in trace:
  if a[0]=='sweep':transfers.setdefault(json.dumps(a[4][:7]),len(transfers))
 lines=[common,'def p : PartialMachine := '+partial(c)+'\n']
 for spec,i in transfers.items():
  right,q,lp,rp,I,O,n=json.loads(spec);lines.append(f'def d{i} : Transfer := ⟨{str(right).lower()},{q},{lb(lp)},{lb(rp)},{lb(I)},{lb(O)},{n}⟩\ntheorem hd{i} : symRun p {n} d{i}.sweep.oneSrc = some d{i}.sweep.oneDst := by decide +kernel\n')
 lines.append('end '+ns+'\n');(out/(name+'Table.lean')).write_text(''.join(lines))
 modules=[];parts=[];total=0;z=(0,0,0)
 for j in range(0,len(trace),per):
  rows=trace[j:j+per];pname=f'{name}Part{j//per:04d}';modules.append(pname);start=total;origin=z
  lines=[f'import {name}Table\n',header,f'namespace {ns}.{pname}\n',opens,f'def z0 : Cfg := {lit(z)}\n']
  for i,a in enumerate(rows,1):
   typ,n,src,dst,*spec=a;assert tuple(src)==z;z=tuple(dst);total+=n
   lines.append(f'def z{i} : Cfg := {lit(z)}\ntheorem h{i} : FastStack.run p {n} z{i-1} = some z{i} := by\n')
   if typ=='step':lines.append('  decide +kernel\n')
   else:
    spec=spec[0];di=transfers[json.dumps(spec[:7])];k,l,r=spec[7:];lines.append(f'  exact fastSweep p d{di} hd{di} {k} 0x{l:x} 0x{r:x}\n')
  lines.append(f'theorem segment : FastStack.run p {total-start} {lit(origin)} = some {lit(z)} := by\n  exact {combine([(f"h{i}",a[1]) for i,a in enumerate(rows,1)])[0]}\n#print axioms segment\nend {ns}.{pname}\n');(out/(pname+'.lean')).write_text(''.join(lines));parts.append((pname+'.segment',total-start))
 assert 2*z[0]+(z[1]&1)==slot
 lines=[''.join('import '+m+'\n' for m in modules),header,f'namespace {ns}\n',opens,f'theorem prefixRun : FastStack.run p {total} FastStack.start = some {lit(z)} := by\n  exact {combine(parts)[0]}\n',f'def s : Slot := ({slot//2},{str(bool(slot%2)).lower()})\n']
 lines.append('theorem hno : weightedTNFNoAssignedHalt p := by\n  intro s\n  rcases s with ⟨q,b⟩\n  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel\n')
 lines.append(f'theorem cover : Cover (WeightedBound {B}) p := fastLast (s := s) prefixRun (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hno\ndef keys : List (List (Option Transition)) := [key p]\ntheorem covered : CoveredKeys {B} keys := consCovered cover (emptyCovered {B})\n#print axioms covered\nend {ns}\n');(out/(name+'.lean')).write_text(''.join(lines));print(name,total,len(modules),len(transfers),flush=True)
def replay(roster,out):
 raw=roster.read_bytes()
 assert hashlib.sha256(raw).hexdigest()=='9e03bbe0d1faa536f2f5dd0897b351ff82e430d440d8bd67bf74cb08698ba11d'
 tables=raw.decode().splitlines();out.mkdir(parents=True,exist_ok=True)
 for i,(index,n) in enumerate(ANCHORS):emit(tables[index],macro(tables[index],n),out,name(i))
if __name__=='__main__':replay(Path(sys.argv[1]),Path(sys.argv[2]))
