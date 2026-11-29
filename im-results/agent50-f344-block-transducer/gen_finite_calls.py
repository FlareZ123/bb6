#!/usr/bin/env python3
"""Generate arbitrary-tail Lean certificates for all four finite G paths.
Requires the adjacent suffix_acceleration.py and FiniteCertificateCore.lean.
Usage: python3 gen_finite_calls.py [output-directory] [phase ...]
The generated Phase*Calls.lean modules are large; compile one at a time.
This generator is not itself trusted: the emitted proof terms are checked.
"""
import sys,collections
from pathlib import Path
from suffix_acceleration import T,SEED,word,parse,advance,minN,hx,G
sys.setrecursionlimit(10000)
SEEDS=[
 SEED,
 '1866199666186665866619666666599986186665986186596596196619618619618661986618665865966196586198618619965866186199861965861861866186199861866586599965865866596186199965865866186186659661830C8',
 '599865996665986596596661996665861986659986665961999618661996196196199986196596186196598659618618619996598665961966196186186618619865861986198661965861861866196186665861986596661865961986186199861865861986186199659860C32',
 '19966596661966665986198618661866598665865996598619865966596658666199865966618619996586186599966596186596186186659618618618666596619965861996586186619618665961866186619965861861861986186199961986186659961865866186186665961861866186186659661830C8',
]
NS=[23572119538,1654991712,910086158573,30698655160586]
def bl(v):return 'true' if v else 'false'
def ls(s):return '['+','.join(map(str,s))+']'
def bools(s):return '['+','.join(bl(b) for b in s)+']'
class Cert:
 def __init__(self):
  self.lines=[];self.words={};self.calls={};self.paths={};self.directs={};self.n=0;self.count=collections.Counter()
 def W(self,s):
  s=tuple(s)
  if not s:return 'L'
  if s not in self.words:
   rest=self.W(s[1:]);w='w'+str(len(self.words));self.words[s]=w
   expr='L' if rest=='L' else f'{rest} L'
   self.lines.append(f'def {w} (L : List Bool) : List Bool := digit {s[0]} ++ {expr}')
  return self.words[s]
 def bits(self,s):
  w=self.W(s);return 'L' if w=='L' else f'({w} L)'
 def tail(self,s):return f'({self.bits(s)}.tail)'
 def emit(self,kind,typ,body):
  nm=kind+str(self.n);self.n+=1;self.count[kind]+=1
  self.lines.append(f'theorem {nm} (L : List Bool) : {typ} := {body}\n');return nm
 def path(self,n,s,t,body):return self.emit('p',f'GPath {n} {self.tail(s)} {self.tail(t)}',body)
 def C(self,q,s,q2,t,body):return self.emit('c',f'Call {q//4} {q2//4} {self.bits(s)} {self.bits(t)}',body)
 def g_batch(self,N,s):
  s=tuple(s);key=N,s
  if key in self.paths:return self.paths[key]
  assert s and s[0]<8
  if N==0:
   if not hasattr(self,'zero'):self.zero={}
   if s[0] not in self.zero:self.zero[s[0]]=self.path(0,s[:1],s[:1],'.nil _')
   return s,self.zero[s[0]],1
  seg,cut=parse(s)
  if seg:
   M=N;used=[];b=list(s)
   for x,y,r,k in seg:
    E=(M+int(s[x]==5))//2;J=E*3**(r-1);H=(J+int(s[y]==9))//2
    b[x]^=4*(M%2);b[y]^=J%2;M=H*3**(k-1)
    used.append((x,y,r,k));cut=y+k+1
    if M==0:break
   a=self.g_batch(M,s[cut:])
   if a is None:return None
   t,nm,sp=a;b[cut:]=t;t=tuple(b);span=cut+sp
   gs='['+','.join(f'⟨{bl(s[x]==5)},{bl(s[y]==9)},{r-1},{k-1}⟩' for x,y,r,k in used)+']'
   a0=f'(({self.W(s[:span])} []).tail)';b0=f'(({self.W(t[:span])} []).tail)';s0=f'(({self.W(s[cut:span])} []).tail)';t0=f'(({self.W(t[cut:span])} []).tail)'
   nm=self.path(N,s[:span],t[:span],f'by\n  change GPath {N} ({a0}++L) ({b0}++L)\n  exact chain_batch_closed {gs} {N} {M} {a0} {b0} {s0} {t0} (by decide) (by decide) (by decide) (fun L => {nm} L) L')
   self.paths[key]=t,nm,span;return t,nm,span
  if N>1000:return None
  ss=list(s);hist=[]
  for _ in range(N):
   before=tuple(ss);r=G(ss,10000000)
   if r[0]!='ok':return None
   hist.append((before,tuple(ss)))
  calls=[];span=1
  for a,b in hist:
   q,t,cn,sp=self.call(12,a,allow_g=False);assert q==23 and t==b
   calls.append((a,b,cn,sp));span=max(span,sp)
  nm=None;count=0
  for a,b,cn,sp in calls:
   one=self.path(1,a[:span],b[:span],f'Path.one ({cn} {self.bits(a[sp:span])})')
   nm=one if nm is None else self.path(count+1,s[:span],b[:span],f'Path.append ({nm} L) ({one} L)');count+=1
  self.paths[key]=tuple(ss),nm,span;return tuple(ss),nm,span
 def macro(self,q,s,allow_g=True):
  if not s:return None
  if q in (4,16) and s[0] in (8,9):
   i=0
   while i<len(s) and s[i] in (8,9):i+=1
   r=i-1
   if any(b!=9 for b in s[:r]):return None
   j=i
   while j<len(s) and s[j]==6:j+=1
   k=j-i
   if k and j<len(s) and s[j]<8:
    M=3**r;H=(M+(s[r]==9))//2;K=H*3**(k-1)
    t=self.g_batch(K,s[j:])
    if t is not None:
     z,nm,sp=t;out=s[:r]+(s[r]^(M%2),)+s[i:j]+z;span=j+sp
     body=f'by\n  have h := y_batch {k-1} {M} {bl(s[r]==9)} {self.tail(s[j:span])} {self.tail(z[:sp])} ({nm} L)\n  exact Path.single (nines_batch {r} 1 _ _ h) {q//4} (Or.{"inl" if q==4 else "inr"} rfl)'
     return 3,out,self.C(q,s[:span],3,out[:span],body),span
  if q in (4,12,8) and s[0]==(2 if q==8 else 6):
   i=1
   while i<len(s) and s[i]==6:i+=1
   if i<len(s) and s[i]<8:
    K=3**(i-1)*(2 if q==12 else 1);t=self.g_batch(K,s[i:])
    if t is not None:
     z,nm,sp=t;out=(2,)+s[1:i]+z;span=i+sp
     body=f'by\n  intro b r\n  exact (finite_all_sizes {i-1}).{ {4:"1",12:"2.1",8:"2.2"}[q]} {self.tail(s[i:span])} {self.tail(z[:sp])} ({nm} L) b r'
     return 7,out,self.C(q,s[:span],7,out[:span],body),span
  return None
 def call(self,q,s,allow_g=True):
  s=tuple(s);key=q,s
  if key in self.calls:return self.calls[key]
  m=self.macro(q,s,allow_g)
  if m:self.calls[key]=m;return m
  assert s,'pad more zeros'
  iq=q;b=s[0];rest=s[1:];trace=[];span=1
  for _ in range(10000):
   tr=T[q,b];assert tr is not None,(q,b)
   q2,d,b2,c=tr
   if d==-1:
    trace.append(('R',q,b,rest,q2,b2,c));out=(b2,)+rest
    key2=iq,s[:span]
    if key2 in self.directs:nm=self.directs[key2]
    else:
     lines=[f'    ent {iq//4} {s[0]} {self.bits(s[1:span])} (rb::rr)']
     for rec in trace:
      typ,qq,bb,rr,qx,bx,cc,*other=rec
      if typ=='R':lines.append(f'    _ ⟹₅₀ outR {qx//4} {bx} {self.bits(rr[:span-1])} rr rb := ⟨{cc},by decide,rfl⟩')
      else:
       q3,rest2,cn,sp=other
       lines.append(f'    _ ⟹₅₀ outL {qx//4} {bx} {self.bits(rr[:span-1])} (rb::rr) := ⟨{cc},by decide,rfl⟩')
       bits=[(bx>>(3-o))&1 for o in range(4)][::-1];right='::'.join([bl(v) for v in bits[1:]]+['rb','rr'])
       lines.append(f'    _ ⟹₅₀ leftIn {q3//4} {bx} {self.bits(rest2[:span-1])} (rb::rr) := {cn} {self.bits(rr[sp:span-1])} {bl(bits[0])} ({right})')
     body='by\n  intro rb rr\n  calc\n'+'\n'.join(lines);body=body.replace('\n    _ ⟹₅₀',' ⟹₅₀',1)
     nm=self.C(iq,s[:span],q2,out[:span],body);self.directs[key2]=nm
    res=q2,out,nm,span;self.calls[key]=res;return res
   q3,rest2,cn,sp=self.call(q2,rest);span=max(span,1+sp)
   trace.append(('L',q,b,rest,q2,b2,c,q3,rest2,cn,sp));q,b,rest=q3,b2,rest2
  raise RuntimeError('loop')
 def safe_path(self,N,s):
  s=tuple(s);initial=s;total=0;nm=None
  while N:
   seg,cut=parse(s);tail=list(s[cut:]);K,b,c=advance(N,list(s),seg)
   bad=None
   for j in range(min(K,100000)):
    r=G(tail,10000000)
    if r[0]!='ok':bad=j+1;break
   else:assert K<=100000
   M=N if bad is None else minN(bad,s,seg)-1
   if M:
    a=self.g_batch(M,s);assert a is not None,(M,hx(s));s1,cn,span=a
    whole=self.path(M,s,s1,f'{cn} {self.bits(s[span:])}')
    nm=whole if nm is None else self.path(total+M,initial,s1,f'Path.append ({nm} L) ({whole} L)')
    total+=M;N-=M;s=s1
   if bad is not None:
    assert N>0
    q,t,cn,span=self.call(12,s);assert q==23 and t[0]<8,(q,hx(s))
    one=self.path(1,s,t,f'Path.one ({cn} {self.bits(s[span:])})')
    nm=one if nm is None else self.path(total+1,initial,t,f'Path.append ({nm} L) ({one} L)')
    total+=1;N-=1;s=t
  return s,nm or self.path(0,s,s,'.nil _')
 def file(self,path,ns):
  Path(path).write_text('import FiniteCertificateCore\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent50F344Finite.'+ns+'\nopen BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50F344Finite\n'+'\n'.join(self.lines)+'\nend BB6.Agent50F344Finite.'+ns+'\n')
def main():
 out=Path(sys.argv[1] if len(sys.argv)>1 else '.')
 out.mkdir(parents=True,exist_ok=True)
 phases=[int(x) for x in sys.argv[2:]] or list(range(4))
 for i in phases:
  c=Cert();s=tuple(word(SEEDS[i]))+(0,)
  c.lines.append(f'def initialBlocks : List Nat := [{",".join(map(str,s))}]')
  c.lines.append('def initialBits : List Bool := tailBits initialBlocks []')
  t,p=c.safe_path(NS[i]-1,s)
  print('phase',i,'nodes',c.count,'wordcount',len(c.words),'end',hx(t),'name',p,flush=True)
  c.lines.append(f'def finalBlocks : List Nat := [{",".join(map(str,t))}]')
  c.lines.append('def finalBits : List Bool := tailBits finalBlocks []')
  c.lines.append(f'#print axioms {p}')
  c.file(out/f'Phase{i}Calls.lean',f'Phase{i}')
if __name__=='__main__':main()
