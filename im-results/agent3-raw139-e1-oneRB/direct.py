#!/usr/bin/env python3
"""Direct SMT finite regular-invariant synthesis. Uses ice.py's Z3 binding.
No witness is asserted without the independent unbounded product check.
"""
from ice import Solver,verify,check_base
from backward import transducer,VALID,IDX
import sys,time,json

def solve(nl,nr,timeout=300000):
    s=Solver(nl,nr);bl,br=s.bl,s.br;bv=s.bv
    L=[bv(i,bl) for i in range(nl)];R=[bv(i,br) for i in range(nr)];z0=R[0]
    a=[];add=lambda x:a.append('(assert '+x+')')
    a.append(f'(set-option :timeout {timeout})')
    a.append(f'(declare-fun incl ((_ BitVec {br}) (_ BitVec {br})) Bool)')
    for g in range(3):a.append(f'(declare-fun P{g} ((_ BitVec {bl})) Bool)')
    add(f'(P0 {L[0]})')
    for p in L:
        for g in range(3):
            for b in range(2):
                g2=VALID[g][b]
                if g2<3:add(f'(=> (P{g} {p}) (P{g2} (l{b} {p})))')
    for p in R:
      add(f'(incl {p} {p})')
      add(f'(incl {z0} {p})')
      if p!=z0:add(f'(not (incl {p} {z0}))')
      for q in R:
        for b in range(2):add(f'(=> (incl {p} {q}) (incl (r{b} {p}) (r{b} {q})))')
    def read(p,w,phase=False):
      for c in w:
        f='ee' if c=='E' else ('r' if phase else 'l')+c
        p=f'({f} {p})'
        if c=='E':phase=True
      return p
    def valid(g,w):
      for c in w:g=VALID[g][IDX[c]]
      return g!=4
    def guarded(x,guards):return x if not guards else f'(=> (or {" ".join(guards)}) {x})'
    def fixed(x,y,start=False):
      for p in L[:1] if start else L:
        cond=f'(incl {read(p,x)} {read(p,y)})'
        if start:add(cond)
        else:
          guards=[f'(P{g} {p})' for g in range(3) if valid(g,x)]
          if guards:add(guarded(cond,guards))
    for x,y in [('E01','10E'),('E0000','1E101'),('E0010','11E01'),('E0011','E1010'),('E100','E101'),('E110','1E01')]:fixed(x,y)
    for b in '01':fixed(b+'E111','E'+b+'010')
    fixed('E111','E0010',True)
    loops=[
      ('F', '10','E11',False),('F','','E01',True),
      *[('F',b+'101','E'+b+'010',False) for b in '01'],('F','101','E0010',True),
      *[('C',b+'10','E'+b+'01',False) for b in '01'],('C','10','E001',True),
      ('C','101','E111',False),('C','1','E011',True)]
    for mode in ['F','C']:
      a.append(f'(declare-fun loop{mode} ((_ BitVec {bl}) (_ BitVec {br})) Bool)')
      out='10' if mode=='F' else '01';endin='E101' if mode=='F' else 'E0001';endout='101' if mode=='F' else '0101'
      for p in L:
        for q in R:
          add(f'(=> (loop{mode} {p} {q}) (loop{mode} {read(p,"11")} {read(q,out,True)}))')
          add(f'(=> (loop{mode} {p} {q}) (incl {read(p,endin)} {read(q,endout,True)}))')
      for m,x,y,start in loops:
        if m!=mode:continue
        for p in L[:1] if start else L:
          cond=f'(loop{mode} {read(p,x)} {read(p,y)})'
          if start:add(cond)
          else:
            guards=[f'(P{g} {p})' for g in range(3) if valid(g,x+'E')]
            if guards:add(guarded(cond,guards))
    print('SOLVE',nl,nr,'clauses',len(a),flush=True);s.eval('\n'.join(a));t=time.time();res,D=s.solve();print('RESULT',nl,nr,res,'seconds',time.time()-t,flush=True)
    if res=='sat':
      check_base(D);wits,ns=verify(D,transducer(),1);print('VERIFY',wits,ns,flush=True)
      if not wits:json.dump(D,open(f'direct-{nl}-{nr}.json','w'));print('CERTIFICATE CANDIDATE',D,flush=True)
    return res,D
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 300000)
