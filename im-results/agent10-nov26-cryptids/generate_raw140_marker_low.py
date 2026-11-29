from dataclasses import dataclass
from functools import lru_cache
# The nine fixed rows; code 24 denotes an undefined row.
TABLE=(7,24,11,12,15,1,6,18,4,17,24,24)
@lru_cache(None)
def block_exit(q,d,b):
 pos=0 if d else 2;steps=0;seen=set()
 while 0<=pos<3:
  if (pos,q,b) in seen:return None
  seen.add((pos,q,b));t=TABLE[2*q+((b>>pos)&1)]
  if t==24:return None
  b=(b&~(1<<pos))|(((t>>1)&1)<<pos);q=t>>2
  pos+=1 if t&1 else -1;steps+=1
 return q,int(pos>=3),b,steps
tails=('62','64','6221','6421','6405','62542')
@dataclass(frozen=True)
class C:
 a:int=0;b:int=0;c:int=0
 def __add__(s,o):return C(s.a+o.a,s.b+o.b,s.c+o.c)
 def __sub__(s,o):return C(s.a-o.a,s.b-o.b,s.c-o.c)
 def __mul__(s,n):return C(s.a*n,s.b*n,s.c*n)
 def __str__(s):return '+'.join(([f'{s.a}p'] if s.a else [])+([f'{s.b}q'] if s.b else [])+([str(s.c)] if s.c else [])) or '0'
 def __repr__(s):return str(s)
 def lean(s):
  out=[]
  for k,v in [(s.a,'p'),(s.b,'q')]:
   if k:out.append(v if k==1 else f'{k}*{v}')
  if s.c:out.append(str(s.c))
  r='+'.join(out) or '0'
  return f'({r})' if len(out)>1 else r
ONE=C(0,0,1);ZERO=C()
class Blocked(Exception):pass

def push(L,b,n):
 if n==ZERO:return
 if not L and b==0:return
 if L and L[0]!='X' and L[0][0]==b:L[0]=(b,L[0][1]+n)
 else:L.insert(0,(b,n))
def pop(L,n):
 if not L:
  assert n==ONE
  return 0
 if L[0]=='X':raise Blocked('read frame')
 a,c=L[0];d=c-n
 if min(d.a,d.b,d.c)<0:raise Blocked(f'need split {c} - {n}')
 L.pop(0)
 if d!=ZERO:L.insert(0,(a,d))
 return a

def fmt(L):
 if not L:return '[]'
 if L[0]=='X':assert len(L)==1;return 'X'
 a,c=L[0];Y=fmt(L[1:])
 if c.a or c.b or c.c>=3:return f'(U {a} {c.lean()} ++ {Y})' if Y!='[]' else f'(U {a} {c.lean()})'
 return '('+' :: '.join([f'S {a}']*c.c+[Y])+')'
def cfg(q,d,L,R):return f'boundary {q} {str(bool(d)).lower()} {fmt(L)} {fmt(R)}'
def symbols(R):
 st=[]
 for a in reversed(R):push(st,a,ONE)
 return st

def derive(R0,k,P=2,Q=0,lim=10000):
 L=[(3,C(1,0,P)),(1,ONE),(3,C(0,1,Q)),(5,C(0,0,k)),'X'];R=symbols(R0);q,d=0,1;body=[];total=ZERO
 def record(pre,co,lemma):
  nonlocal total
  total+=co;body.append((pre,co,lemma,cfg(q,d,L,R)))
 for _ in range(lim):
  if body and L==['X'] and not d:return chr(65+q)+'L',L,R,body,total
  if (q,d)==(1,0) and R==symbols([2,3]+[2]*7+[3,1]) and L==[(3,C(1,0,1)),(1,ONE),(3,C(0,1,3)),(5,ONE),'X']:
   return 'BL',L,R,body,total
  pre=cfg(q,d,L,R)
  if (q,d)==(4,1) and L and L[0]!='X' and L[0][0]==1 and R and R[0][0]==1:
   n=R[0][1];pop(L,ONE);pop(R,n);lemma=f'Raw140ERSweep.many {n.lean()} {fmt(L)} {fmt(R)}';push(L,3,n);push(L,1,ONE);record(pre,n*19,lemma);continue
  side=R if d else L
  if side and side[0]=='X':return 'FRAME',L,R,body,total
  a,c=side[0] if side else (0,ONE)
  e=block_exit(q,d,a)
  if e is None:return 'UNDEFINED',L,R,body,total
  r,z,b,v=e;dr='R' if d else 'L'
  sweep=(r,z)==(q,d) and c!=ONE and bool(side)
  n=c if sweep else ONE
  try:pop(side,n)
  except Blocked as e:return str(e),L,R,body,total
  l0,r0=fmt(L),fmt(R)
  if sweep:lemma=f'sweep{dr} base {q} (S {a}) (S {b}) {v} {n.lean()} {l0} {r0} (by rfl)'
  else:lemma=f'step{dr} base {q} {r} {str(bool(z)).lower()} (S {a}) (S {b}) {v} {l0} {r0} (by rfl)'
  q,d=r,z;push(L if z else R,b,n);record(pre,n*v,lemma)
 return 'LIMIT',L,R,body,total

# Emit proof terms: every transition/sweep is checked by Lean; this script is not trusted.
SIMP='U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,Bool.false_eq_true,ite_false,ite_true,rep_cons,Szero,left_zero,right_zero,Nat.zero_add,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_comm'
def emit():
 print('import Raw140BMarker\nnamespace Raw140BMarkerLow\nopen BB6BlockFAR Raw140Orbit Raw140Extra\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.unusedSimpArgs false\nattribute [local irreducible] boundary run\n')
 names=[]
 for R,k in zip([tuple(map(int,'644'*n+s)) for n in range(2) for s in tails],[2,3,2,4,4,4,4,4,4,6,6,5]):
  P,Q=2,0
  typ,L,Y,body,total=derive(R,k,P,Q)
  assert typ in ('EL','BL'),(R,typ,L,Y)
  start=cfg(0,1,[(3,C(1,0,P)),(1,ONE),(3,C(0,1,Q)),(5,C(0,0,k)),'X'],symbols(R))
  end=cfg(ord(typ[0])-65,typ[1]=='R',L,Y)
  name='route'+''.join(map(str,R));names.append(name)
  print(f'theorem {name} (p q : Nat) (X : List Sym) :\n    run base {total.lean()} ({start}) = some ({end}) := by')
  for i,(pre,co,lemma,post) in enumerate(body):
   print(f'  have h{i} : run base {co.lean()} ({pre}) = some ({post}) := by\n    simpa only [{SIMP}] using {lemma}')
  # Join incrementally rather than constructing a deep nested term.
  print('  have h := h0')
  for i in range(1,len(body)):print(f'  replace h := join h h{i}')
  print(f'  rw [show ('+'+'.join(c.lean() for _,c,_,_ in body)+f') = {total.lean()} by omega] at h\n  exact h\n')
 for n in names:print('#print axioms '+n)
 print('end Raw140BMarkerLow')
if __name__=='__main__':emit()
