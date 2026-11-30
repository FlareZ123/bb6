#!/usr/bin/env python3
"""ICE candidate synthesis. libz3.so.4 via ctypes, no Python package needed.
Full transducer product independently tests closure; final Lean certificate still needed.
"""
import ctypes as C, re, sys, time, json
from backward import transducer,VALID,IDX
z=C.CDLL('libz3.so.4')
z.Z3_mk_config.restype=C.c_void_p
z.Z3_mk_context.argtypes=[C.c_void_p];z.Z3_mk_context.restype=C.c_void_p
z.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p];z.Z3_eval_smtlib2_string.restype=C.c_char_p
z.Z3_del_context.argtypes=[C.c_void_p]
z.Z3_del_config.argtypes=[C.c_void_p]
class Solver:
 def __init__(self,nl,nr):
    self.nl=nl;self.nr=nr;self.bl=max(1,(nl-1).bit_length());self.br=max(1,(nr-1).bit_length());cfg=z.Z3_mk_config();self.ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg);self.ids={};self.n=0
    bl,br=self.bl,self.br
    s=['(set-option :produce-models true)','(set-option :timeout 30000)']
    for f,b1,b2 in [('l0',bl,bl),('l1',bl,bl),('ee',bl,br),('r0',br,br),('r1',br,br)]:
      s.append(f'(declare-fun {f} ((_ BitVec {b1})) (_ BitVec {b2}))')
    for f,n1,n2,b1,b2 in [('l0',nl,nl,bl,bl),('l1',nl,nl,bl,bl),('ee',nl,nr,bl,br),('r0',nr,nr,br,br),('r1',nr,nr,br,br)]:
      if n2<2**b2:
       for i in range(n1):s.append(f'(assert (bvult ({f} {self.bv(i,b1)}) {self.bv(n2,b2)}))')
    s += [f'(assert (= (r{a} {self.bv(0,br)}) {self.bv(0,br)}))' for a in '01']
    self.eval('\n'.join(s))
    self.add([(None,'1'*k+'E'+('101' if k%2 else '0001')) for k in range(2*nl+1)])
    self.add([('E101'+'0'*nr,None)])
 def __del__(self):
    if hasattr(self,'ctx'):z.Z3_del_context(self.ctx)
 def eval(self,s):
    v=z.Z3_eval_smtlib2_string(self.ctx,s.encode()).decode()
    if '(error ' in v: raise RuntimeError(v[:3000])
    return v
 def bv(self,i,b):return f'(_ bv{i} {b})'
 def expr(self,w,stmts):
    if w=='':return self.bv(0,self.bl)
    if w in self.ids:return self.ids[w]
    i=0
    for j in range(len(w)-1,0,-1):
      if w[:j] in self.ids:i=j;break
    p=self.ids[w[:i]] if i else self.bv(0,self.bl); right='E' in w[:i]
    for j in range(i,len(w)):
      c=w[j];f='ee' if c=='E' else ('r' if right else 'l')+c
      if c=='E':right=True
      b=self.br if right else self.bl;name=f'p{self.n}';self.n+=1
      stmts.append(f'(declare-fun {name} () (_ BitVec {b})) (assert (= {name} ({f} {p})))')
      self.ids[w[:j+1]]=name;p=name
    return p
 def add(self,pairs):
    s=[];zero=self.bv(0,self.br)
    for x,y in pairs:
      if x is None:yy=self.expr(y,s);s.append(f'(assert (= {yy} {zero}))')
      elif y is None:xx=self.expr(x,s);s.append(f'(assert (distinct {xx} {zero}))')
      else:xx=self.expr(x,s);yy=self.expr(y,s);s.append(f'(assert (=> (= {yy} {zero}) (= {xx} {zero})))')
    self.eval('\n'.join(s))
 def solve(self):
    ans=self.eval('(check-sat)').strip()
    if ans!='sat':return ans,None
    terms=[]
    for f,n,b in [('l0',self.nl,self.bl),('l1',self.nl,self.bl),('ee',self.nl,self.bl),('r0',self.nr,self.br),('r1',self.nr,self.br)]:
      terms += [f'({f} {self.bv(i,b)})' for i in range(n)]
    ans=self.eval('(get-value ('+' '.join(terms)+'))')
    vals=[int(v[1:],16 if v[0]=='x' else 2) for v in re.findall(r'\) #(x[0-9a-f]+|b[01]+)\)',ans)]
    assert len(vals)==3*self.nl+2*self.nr,(ans[:1000],len(vals))
    L=list(zip(vals[:self.nl],vals[self.nl:2*self.nl],vals[2*self.nl:3*self.nl]));R=list(zip(vals[3*self.nl:3*self.nl+self.nr],vals[3*self.nl+self.nr:]));return 'sat',(L,R)
def delta(D,q,a):
    L,R=D
    if q>=len(L):
      if a==2:return -1
      return len(L)+R[q-len(L)][a]
    return L[q][a]+(len(L) if a==2 else 0)
def accept(D,w):
    q=0
    for c in w:q=delta(D,q,IDX[c]);assert q>=0
    return q==len(D[0])
def verify(D,T,maxw=20):
    n=len(D[0]);start=(T.start,0,0,0);q=[start];prev={start:None};wits=[]
    def path(v):
      xx=[];yy=[]
      while prev[v] is not None:
        v,a,o=prev[v];xx.append('01E'[a] if a is not None else '');yy.append(o)
      return ''.join(xx[::-1]),''.join(yy[::-1])
    for v in q:
      t,x,y,g=v
      if t in T.finals and g==3 and x!=n and y==n:
        w=path(v);assert not accept(D,w[0]) and accept(D,w[1]);wits.append(w)
        if len(wits)>=maxw:break
      for a,o,t2 in T.edges[t]:
        if a is None:x2=x;g2=g
        else:
          g2=VALID[g][a]
          if g2==4:continue
          x2=delta(D,x,a)
        if x2==n:continue
        y2=y
        for c in o:y2=delta(D,y2,IDX[c])
        if y2<0:continue
        u=(t2,x2,y2,g2)
        if u not in prev:prev[u]=(v,a,o);q.append(u)
    return wits,len(q)
def check_base(D):
    nl,nr=map(len,D)
    assert all(D[1][0][i]==0 for i in range(2))
    for k in range(2*nl+1):assert accept(D,'1'*k+'E'+('101' if k%2 else '0001'))
    assert not accept(D,'E101'+'0'*nr)
def learn(nl,nr,steps=1000):
    T=transducer();s=Solver(nl,nr);t0=time.time();P=set()
    for i in range(steps):
      a=time.time();res,D=s.solve();dt=time.time()-a
      if res!='sat':print('STOP',nl,nr,i,res,'seconds',round(time.time()-t0,1),flush=True);return False
      check_base(D);wits,ns=verify(D,T,100)
      if not wits:
        print('CERTIFICATE CANDIDATE',nl,nr,D,flush=True);json.dump(D,open(f'ice-{nl}-{nr}.json','w'));return True
      wits=list(set(wits)-P);assert wits
      P.update(wits);s.add(wits)
      if i%5==0 or i<5:print(nl,nr,i,'constraints',len(P),'prefixes',s.n,'product',ns,'witness',wits[0], 'solve',round(dt,2),'time',round(time.time()-t0,1),flush=True)
    return False
if __name__=='__main__':learn(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 1000)
