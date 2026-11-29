#!/usr/bin/env python3
"""Untrusted discovery and Lean source generation for Raw133's run-block pair.
The generated proof checks every inverse-edge prefix case and every symbolic
primitive replay in Lean's kernel. No discovery output is trusted.
"""
from collections import defaultdict, deque
from functools import lru_cache
from pathlib import Path
import argparse
import time

class Abstract:
 def __init__(self,kl,kr,maxlen=24,limit=500000):
  self.k=(kl,kr);self.maxlen=maxlen;self.limit=limit
  self.tab=[[()],[()]];self.ids=[{():0},{():0}];self.edges=[defaultdict(set),defaultdict(set)];self.watch=[defaultdict(set),defaultdict(set)]
  for e in self.edges:e[0].add((None,0))
  self.todo=deque([(0,0)]);self.inqueue={(0,0)};self.seen={(0,0)};self.queries=0;self.reasons={};self.current=None
 def enqueue(self,x,dirty=False):
  if x not in self.seen:
   self.seen.add(x);self.reasons[x]=self.current
   if len(self.seen)>self.limit:raise RuntimeError('cap')
   dirty=True
  if dirty and x not in self.inqueue:self.inqueue.add(x);self.todo.append(x)
 def push(self,d,t,pre):
  if t is None:return pre
  if (t>self.maxlen if d==0 else max(t)>self.maxlen):raise RuntimeError(('overflow',d,t))
  desc=(t,)+self.tab[d][pre][:self.k[d]-1];i=self.ids[d].get(desc)
  if i is None:i=len(self.tab[d]);self.ids[d][desc]=i;self.tab[d].append(desc)
  e=(t,pre)
  if e not in self.edges[d][i]:
   self.edges[d][i].add(e)
   for x in self.watch[d][i]:self.enqueue(x,True)
  return i
 def pop(self,d,i):
  self.watch[d][i].add(self.current);self.queries+=1
  return tuple(self.edges[d][i])
 def expand(self,l,r):
  # enumerate exact prefix cases. Blank pop returns (None,0).
  for t,rt in self.pop(1,r):
   if t is None:self.handle(l,0,None,0)
   else:
    z,a=t
    if z==1:
     for u,ut in self.pop(1,rt):self.handle(l,a,None if u is None else (u[0]-1,u[1]),ut)
    else:self.handle(l,0,(z-2,a),rt)
 def handle(self,l,n,s,rt):
  for x,lt in self.pop(0,l):
   m=x or 0;k=m+n+2
   if s is None:self.enqueue((lt,self.push(1,(k,3),0)));continue
   z,a=s
   if z>=2:
    if z==2:out=self.push(1,(k,a+3),rt)
    else:out=self.push(1,(k,3),self.push(1,(z-2,a),rt))
    self.enqueue((lt,out));continue
   raised=self.push(0,k,lt)
   if z==0:
    if a>=3:self.enqueue((raised,self.push(1,(2,a-2),rt)));continue
    if a==1:raised=self.push(0,1,raised)
    for y,yt in self.pop(1,rt):
     if y is None:self.enqueue((raised,0));continue
     w,b=y
     if a==1 and w==1:raise RuntimeError(('B1',self.current,n,s,y))
     self.enqueue((raised,self.push(1,(w+(2 if a==2 else -1),b),yt)))
    continue
   assert z==1;raised=self.push(0,0,raised)
   if a>=2:self.enqueue((raised,self.push(1,(1,a-1),rt)));continue
   for y,yt in self.pop(1,rt):self.enqueue((raised,0 if y is None else self.push(1,(y[0]+1,y[1]),yt)))
 def run(self):
  i=0;start=time.monotonic()
  try:
   while self.todo:
    x=self.todo.popleft();self.inqueue.remove(x);self.current=x;self.expand(*x);i+=1
    if i%100000==0:print('progress',i,len(self.seen),list(map(len,self.tab)),len(self.todo),round(time.monotonic()-start,1),flush=True)
  except RuntimeError as e:
   print('FAIL',self.k,e,'seen',len(self.seen),'states',list(map(len,self.tab)),'expansions',i,'time',round(time.monotonic()-start,2),flush=True);return False
  print('SUCCESS',self.k,len(self.seen),list(map(len,self.tab)),i,round(time.monotonic()-start,2),flush=True);return True

def emit(a, out):
    out.mkdir(parents=True, exist_ok=True)
    seen = sorted(a.seen)
    edges = [[sorted((x,t) for x,t in e[i] if x is not None)
              for i in range(len(a.tab[d]))] for d,e in enumerate(a.edges)]
    pushes = [[[] for _ in e] for e in edges]
    for d,e in enumerate(edges):
        for i,es in enumerate(e):
            for x,t in es:
                pushes[d][t].append((x,i))
        for es in pushes[d]:
            es.sort()
            assert len({x for x,_ in es}) == len(es)

    @lru_cache(None)
    def prefixes(d,i,n):
        if i == 0 or n == 0:
            return [((),i,i==0)]
        return [((x,)+w,j,c) for x,t in edges[d][i]
                for w,j,c in prefixes(d,t,n-1)]

    traces = set()
    groups, group, cost = [], [], 0
    cases = 0
    for i,j in seen:
        lp,rp = prefixes(0,i,1),prefixes(1,j,3)
        n = len(lp)*len(rp)
        if group and cost+n > 150:
            groups.append(group); group=[]; cost=0
        group.append((i,j)); cost+=n; cases+=n
        for l,_,lc in lp:
            for r,_,rc in rp:
                traces.add((l,r,lc,rc))
    if group:
        groups.append(group)
    traces=sorted(traces)
    assert (len(seen),list(map(len,edges)),cases,len(traces),len(groups)) == (1336,[71,447],9043,282,67)

    def lean(x):
        if isinstance(x,bool): return str(x).lower()
        if isinstance(x,tuple): return '('+','.join(map(lean,x))+')'
        if isinstance(x,list): return '['+','.join(map(lean,x))+']'
        return str(x)
    def array(xs): return '#[\n  '+',\n  '.join(map(lean,xs))+'\n]'
    live=[[] for _ in edges[0]]
    for i,j in seen: live[i].append(j)
    opts='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    ns='namespace BB6.Agent17RunBlockProof\n'
    end='end BB6.Agent17RunBlockProof\n'
    open_='open BB6.Agent17RunBlock\n'
    graphs=['⟨'+array(edges[d])+',\n'+array(pushes[d])+'⟩' for d in range(2)]
    trace_values=[(list(l),list(r),lc,rc) for l,r,lc,rc in traces]
    data='import Raw133RunBlock\n'+opts+ns+'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent17RunBlock\n\n'
    data+='def cert : Cert := ⟨'+',\n'.join(graphs+[array(live),'[\n  '+',\n  '.join(map(lean,trace_values))+'\n]'])+'⟩\n'+end
    (out/'Raw133RunBlockData.lean').write_text(data)
    base='import Raw133RunBlockData\n'+opts+ns+open_
    (out/'Raw133RunBlockTrace.lean').write_text(base+'theorem traces_checked : cert.traces.all traceCheck = true := by decide +kernel\n#print axioms traces_checked\n'+end)
    for i,g in enumerate(groups):
        (out/f'Raw133RunBlockGroup{i:02}.lean').write_text(base+f'def group{i} : List (Nat × Nat) := {lean(g)}\ntheorem checked{i} : group{i}.all cert.pairCheck = true := by decide +kernel\n'+end)
    main='import Raw133RunBlockTrace\n'+''.join(f'import Raw133RunBlockGroup{i:02}\n' for i in range(len(groups)))+opts+ns+open_
    main+='theorem roster : cert.pairs = '+' ++ '.join(f'group{i}' for i in range(len(groups)))+' := by decide +kernel\n\n'
    main+='theorem checked : cert.check = true := by\n  have h0 : cert.member 0 0 = true := by decide +kernel\n  rw [Cert.check,h0,traces_checked,roster]\n  simp only [List.all_append,'+','.join(f'checked{i}' for i in range(len(groups)))+',Bool.true_and]\n\n'
    main+='open BB6Coverage BB6.Agent13BlankDelay\n\ntheorem safeRC (m : Machine) (hm : compatible (table false) m) : NeverHalts m := cert.sound checked false m hm\ntheorem safeLE (m : Machine) (hm : compatible (table true) m) : NeverHalts m := cert.sound checked true m hm\n#print axioms safeRC\n#print axioms safeLE\n'+end
    (out/'Raw133RunBlockProof.lean').write_text(main)
    print(f'Emitted {len(groups)} groups, {cases} prefix cases, {len(traces)} distinct replay cases')

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    a=Abstract(4,4,maxlen=30)
    if not a.run(): raise SystemExit(1)
    emit(a,args.out)
