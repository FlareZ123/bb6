# Deterministic proof generator for all twelve low B-bank routes.
from collections import deque
from functools import lru_cache
base=(7,24,11,12,15,1,6,18,4,17,24,24)
tails=('62','64','6221','6421','6405','62542')
@lru_cache(None)
def exit(M,q,d,b):
    p=0 if d else 2; k=0; seen=set()
    while 0<=p<3:
        if (p,q,b) in seen:return None
        seen.add((p,q,b))
        a=M[q*2+((b>>p)&1)]
        if a==24:return None
        b=(b&~(1<<p))|(((a>>1)&1)<<p);q=a>>2;p+=1 if a&1 else -1;k+=1
    return q,int(p>=3),b,k

def digits(s):return list(map(int,s))

from dataclasses import dataclass
@dataclass(frozen=True)
class C:
    a:int=0;b:int=0
    def __add__(s,o):return C(s.a+o.a,s.b+o.b)
    def __sub__(s,o):return C(s.a-o.a,s.b-o.b)
    def __mul__(s,k):return C(s.a*k,s.b*k)
    def lean(s):
        if not s.a:return str(s.b)
        v='p' if s.a==1 else f'{s.a}*p'
        return v if not s.b else f'({v}+{s.b})'
    def __repr__(s):return s.lean()
ONE=C(0,1);ZERO=C()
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
    if d.a<0 or d.b<0:raise Blocked(f'need split {c} - {n}')
    L.pop(0)
    if d!=ZERO:L.insert(0,(a,d))
    return a

def fmt(L):
    if not L:return '[]'
    if L[0]=='X':assert len(L)==1;return 'X'
    a,c=L[0];Y=fmt(L[1:])
    if c.a or c.b>=3:return f'(U {a} {c.lean()} ++ {Y})' if Y!='[]' else f'(U {a} {c.lean()})'
    return '('+' :: '.join([f'S {a}']*c.b+[Y])+')'

def cfg(q,d,L,R):return f'boundary {q} {str(bool(d)).lower()} {fmt(L)} {fmt(R)}'

def symbols(R):
    st=[]
    for a in reversed(R):push(st,a,ONE)
    return st

def derive(R0,shift=0,lim=3000):
    L=[(3,C(1,shift)),(5,ONE),'X']; R=symbols(R0);q,d=0,1;body=[];total=ZERO
    def record(pre,co,lemma):
        nonlocal total
        total+=co
        body.append((pre,co,lemma,cfg(q,d,L,R)))
    for _ in range(lim):
        if body and q==0 and d==1 and len(L)==2 and L[0][0]==3 and L[1]=='X':return 'AR',L,R,body,total
        if body and L==['X'] and not d:return chr(65+q)+'L',L,R,body,total
        pre=cfg(q,d,L,R)
        # known 19-step ER loop, arbitrary homogeneous run
        if (q,d)==(4,1) and L and L[0]!='X' and L[0][0]==1 and R and R[0][0]==1:
            n=R[0][1];pop(L,ONE);pop(R,n);lemma=f'Raw140ERSweep.many {n.lean()} {fmt(L)} {fmt(R)}';push(L,3,n);push(L,1,ONE);record(pre,n*19,lemma);continue
        side=R if d else L
        if side and side[0]=='X':return 'FRAME',L,R,body,total
        a,c=side[0] if side else (0,ONE)
        e=exit(base,q,d,a)
        if e is None:return 'UNDEFINED',L,R,body,total
        r,z,b,k=e;dr='R' if d else 'L'
        sweep=(r,z)==(q,d) and c!=ONE and bool(side)
        n=c if sweep else ONE
        try:pop(side,n)
        except Blocked as e:return str(e),L,R,body,total
        l0,r0=fmt(L),fmt(R)
        if sweep:lemma=f'sweep{dr} base {q} (S {a}) (S {b}) {k} {n.lean()} {l0} {r0} (by rfl)'
        else:lemma=f'step{dr} base {q} {r} {str(bool(z)).lower()} (S {a}) (S {b}) {k} {l0} {r0} (by rfl)'
        q,d=r,z;push(L if z else R,b,n);record(pre,n*k,lemma)
    return 'LIMIT',L,R,body,total

import sys
SIMP='U,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc,List.append_nil,List.nil_append,Bool.false_eq_true,ite_false,ite_true,rep_cons,Szero,left_zero,right_zero,Nat.zero_add,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.mul_comm'

def emit(R0,shift=0):
    typ,L,R,body,total=derive(R0,shift)
    if R0==(4,4,4) and shift==3:
        assert typ=='need split p - 1' and L==[(3,C(1,0)),(5,ONE),'X'] and R==symbols([2,3]+[2]*7+[3,1])
        typ='BL'
    if typ not in ['AR','EL','DL','BL','CL','AL','FL']:return None
    q,d=ord(typ[0])-65,typ[1]=='R'; start=cfg(0,1,[(3,C(1,shift)),(5,ONE),'X'],symbols(R0));end=cfg(q,d,L,R)
    name='r'+''.join(map(str,R0))+('_pos' if shift else '')
    print(f'theorem {name} (p : Nat) (X : List Sym) :\n    run base {total.lean()} ({start}) = some ({end}) := by')
    for i,(pre,co,lemma,post) in enumerate(body):
        print(f'  have h{i} : run base ({co.lean()}) ({pre}) = some ({post}) := by\n    simpa only [{SIMP}] using {lemma}')
    expr='h0'
    for i in range(1,len(body)):expr=f'(join {expr} h{i})'
    print(f'  have h := {expr}')
    print('  rw [show ('+'+'.join(c.lean() for _,c,_,_ in body)+f') = {total.lean()} by omega] at h\n  exact h\n')
    return name,typ,L,R

def emit_local():
 print('import Raw140ERSweep\nnamespace Raw14037BLowLocal\nopen BB6BlockFAR Raw140Orbit Raw140Extra\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nattribute [local irreducible] boundary run\n')
 q=deque(tuple(digits('644'*n+tails[s])) for n in range(2) for s in range(6));seen=set();names=[]
 while q:
    R=q.popleft()
    if R in seen:continue
    seen.add(R)
    x=emit(R,3 if R==(4,4,4) else 0)
    assert x is not None,R
    names.append(x[0])
    _,typ,L,R1=x
    if typ=='AR' and all(c.a==0 for a,c in R1):q.append(tuple(a for a,c in R1 for _ in range(c.b)))
 for n in names:print('#print axioms '+n)
 print('end Raw14037BLowLocal')
def compose(R0):
 R=R0;p=0;route=[];total=ZERO
 while True:
    if R==(4,4,4):
        assert p>=3
        t,L,Y,b,c=derive(R,3)
        assert t=='need split p - 1' and L==[(3,C(1,0)),(5,ONE),'X']
        route.append(('r444_pos',p-3,c));endL=[(3,C(1,p-3)),(5,ONE),'X'];endR=Y;endq,endd=1,0
        break
    t,L,Y,b,c=derive(R)
    route.append(('r'+''.join(map(str,R)),p,c))
    if t!='AR':
        assert t=='EL';endL=L;endR=[(a,C(v.a,v.b+v.a*p)) for a,v in Y];endq,endd=4,0;break
    p+=L[0][1].b;R=tuple(a for a,v in Y for _ in range(v.b))
 j=len(route)
 start=cfg(0,1,[(3,C(1,0)),(5,C(0,j)),'X'],symbols(R0));end=cfg(endq,endd,endL,endR)
 name='route'+''.join(map(str,R0))
 for _,p,c in route:total+=C(c.a,c.b+c.a*p)
 print(f'theorem {name} (p : Nat) (X : List Sym) :\n    run base {total.lean()} ({start}) = some ({end}) := by')
 for i,(r,p,c) in enumerate(route):
    print(f'  have h{i} := {r} {C(1,p).lean()} {fmt([(5,C(0,j-i-1)),"X"] if j-i-1 else ["X"])}')
 expr='h0'
 for i in range(1,j):expr=f'(join {expr} h{i})'
 print(f'  have h := {expr}')
 # use simp arithmetic on each cost term before omega, or omega can normalize symbolic linear multiplication
 cost='+'.join(str(c.b) if not c.a else f'({c.a}*{C(1,p).lean()}+{c.b})' for _,p,c in route)
 print(f'  rw [show ({cost}) = {total.lean()} by omega] at h')
 print(f'  simpa only [{SIMP}] using h\n')
 return name

def emit_routes():
 print('import Raw14037BLowLocal\nnamespace Raw14037BLow\nopen BB6BlockFAR Raw140Orbit Raw140Extra Raw14037BLowLocal\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nattribute [local irreducible] boundary run\n')
 names=[compose(tuple(digits('644'*n+s))) for n in range(2) for s in tails]
 for name in names:print('#print axioms '+name)
 print('end Raw14037BLow')

if __name__=='__main__':
    assert len(sys.argv)==2 and sys.argv[1] in ('local','routes')
    (emit_local if sys.argv[1]=='local' else emit_routes)()
