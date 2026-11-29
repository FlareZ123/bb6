"""Linear growth with several synchronized variable blocks."""
from dataclasses import dataclass
from collections import defaultdict,deque
import json,sys,time

@dataclass(frozen=True)
class Tape:
    fixed: tuple[tuple[int,...],...]=((),)
    blocks: tuple[tuple[int,...],...]=()
    def __post_init__(self):assert len(self.fixed)==len(self.blocks)+1
    @classmethod
    def plain(cls,w=()):return cls((tuple(w),),())
    def at(self,k):return sum((f+b*k for f,b in zip(self.fixed,self.blocks)),())+self.fixed[-1]
    def cons(self,v):return Tape(((v,)+self.fixed[0],)+self.fixed[1:],self.blocks)
    def pop(self):
        f=self.fixed[0]
        if f:return f[0],Tape((f[1:],)+self.fixed[1:],self.blocks)
        if self.blocks:raise ValueError('variable head')
        return 0,self
    def plusone(self):return Tape(tuple(f+b for f,b in zip(self.fixed,self.blocks))+(self.fixed[-1],),self.blocks)
    def suffix(self,j):return Tape((self.fixed[0][j:],)+self.fixed[1:],self.blocks)

@dataclass(frozen=True)
class Config:
    q:int
    l:Tape=Tape()
    r:Tape=Tape()
    def at(self,k):return self.q,self.l.at(k),self.r.at(k)

def step(row,c):
    try:
        b,l=c.l.pop();a=row[c.q*2+b]
        if a<=0:return None
        n=a-1;q=n>>2;w=(n>>1)&1
        if n&1:
            b,r=c.r.pop();return Config(q,l.cons(w).cons(b),r)
        return Config(q,l,c.r.cons(w))
    except ValueError:return None

def atom_step(row,q,l,r):
    if l[0]==-1:return None
    a=row[2*q+l[0]]
    if a<=0:return None
    n=a-1;w=(n>>1)&1;q=n>>2
    if n&1:
        if r[0]==-1:return None
        return q,(r[0],w)+l[1:],r[1:]
    return q,l[1:],(w,)+r

def macros(row,c,maxframe=16,maxstep=80):
    for side in (0,1):
        src,dst=(c.l,c.r) if side==0 else (c.r,c.l)
        if not src.blocks or len(src.fixed[0])>maxframe:continue
        rp=src.fixed[0];I=src.blocks[0]
        R=Tape(src.fixed[1:],src.blocks[1:])
        for j in range(min(len(dst.fixed[0]),maxframe)+1):
            lp=dst.fixed[0][:j];L=dst.suffix(j)
            x=lp+(-1,);y=rp+I+(-1,)
            if side==0:x,y=y,x
            q=c.q
            for t in range(1,maxstep+1):
                nxt=atom_step(row,q,x,y)
                if nxt is None:break
                q,x,y=nxt
                if q!=c.q:continue
                xs,xd=(x,y) if side==0 else (y,x)
                if xs!=rp+(-1,) or xd[:j]!=lp or xd[-1]!=-1:continue
                O=xd[j:-1]
                if not O:continue
                src2=Tape((rp+R.fixed[0],)+R.fixed[1:],R.blocks);dst2=Tape((lp,)+L.fixed,(O,)+L.blocks)
                d=Config(q,src2,dst2) if side==0 else Config(q,dst2,src2)
                if d==c:continue
                yield d,('L' if side==0 else 'R',t,lp,rp,I,O,L,R)
                break

def trace(row,N):
    c=Config(0);out=[c]
    for _ in range(N):
        c=step(row,c)
        if c is None:break
        out.append(c)
    return out

def shift(t,i):
    b=t.blocks[i];f=t.fixed
    if not b or not f[i+1] or b[0]!=f[i+1][0]:return None
    v=b[0];return Tape(f[:i]+(f[i]+(v,),f[i+1][1:])+f[i+2:],t.blocks[:i]+(b[1:]+(v,),)+t.blocks[i+1:])

def align(a,b):
    if a==b:return []
    if len(a.blocks)!=len(b.blocks):return None
    L=[];R=[]
    for i in range(len(a.blocks)):
        if len(a.blocks[i])!=len(b.blocks[i]):return None
        while len(a.fixed[i])<len(b.fixed[i]):
            n=shift(a,i)
            if n is None:return None
            L.append((a,n,i,True));a=n
        while len(b.fixed[i])<len(a.fixed[i]):
            n=shift(b,i)
            if n is None:return None
            R.append((n,b,i,False));b=n
        if a.fixed[i]!=b.fixed[i] or a.blocks[i]!=b.blocks[i]:return None
    if a!=b:return None
    return L+R[::-1]

def equivalent(a,b):return a.q==b.q and align(a.l,b.l) is not None and align(a.r,b.r) is not None

def find_path(row,f,base,slope,maxnodes=15000,blocks=2):
    target=Config(f.q,f.l.plusone(),f.r.plusone())
    todo=deque([(f,0,0,())]);seen={(f,0,0)}
    while todo and len(seen)<maxnodes:
        c,a,b,path=todo.popleft()
        if a==base and b==slope and equivalent(c,target):return path,c,target
        if a>base or b>slope:continue
        def add(d,da,db,op):
            if d is None or a+da>base or b+db>slope:return
            k=(d,a+da,b+db)
            if k not in seen:seen.add(k);todo.append((d,a+da,b+db,path+((c,d,op),)))
        for d,op in macros(row,c,12 if blocks==1 else 16,64 if blocks==1 else 80):add(d,0,op[1],op)
        add(step(row,c),1,0,('step',1))
    return None

def insertions(y,x,z):
    D=len(x)-len(y)
    # Two synchronized blocks inserted at (possibly adjacent) cuts.
    for p in range(len(y)+1):
        if x[:p]!=y[:p]:break
        for d in range(1,D):
            A=x[p:p+d]
            if z[p:p+2*d]!=A*2:continue
            for q in range(p,len(y)+1):
                if x[p+d:q+d]!=y[p:q]:break
                B=x[q+d:q+D]
                if x[q+D:]!=y[q:]:continue
                f=Tape((y[:p],y[p:q],y[q:]),(A,B))
                if f.at(2)==z:yield f

def insertions_k(y,x,z,k,max_results=32):
    """Infer k synchronized growing blocks from the 0/1/2-cycle tapes.

    For each block i, the same word is inserted once in x and twice in z;
    the fixed segments between insertions are copied from y.  The recursive
    alignment search is exact and returns only tapes satisfying at(1)=x and
    at(2)=z.
    """
    D=len(x)-len(y)
    if k<1 or D<k or len(z)-len(y)!=2*D:return
    seen=set();yielded=0
    def rec(i,yp,xp,zp,fixed,blocks):
        nonlocal yielded
        if yielded>=max_results:return
        if i==k:
            suffix=y[yp:]
            if x[xp:]==suffix and z[zp:]==suffix:
                f=Tape(tuple(fixed+[suffix]),tuple(blocks))
                if f.at(1)==x and f.at(2)==z and f not in seen:
                    seen.add(f);yielded+=1;yield f
            return
        remaining=k-i;used=sum(len(b) for b in blocks)
        for q in range(yp,len(y)+1):
            F=y[yp:q]
            if x[xp:xp+len(F)]!=F or z[zp:zp+len(F)]!=F:break
            xq=xp+len(F);zq=zp+len(F)
            maxd=D-used-(remaining-1)
            for d in range(1,maxd+1):
                B=x[xq:xq+d]
                if len(B)!=d:break
                if z[zq:zq+2*d]!=B*2:continue
                yield from rec(i+1,q,xq+d,zq+2*d,fixed+[F],blocks+[B])
    yield from rec(0,0,0,0,[],[])


def candidates(tr,blocks,maxgap=2000):
    maxbase=90 if blocks==1 else (48 if blocks>=3 else 64)
    seen=defaultdict(lambda:deque(maxlen=12 if blocks==1 else 20));out=[];dedup=set()
    for t,c in enumerate(tr):
        for side in (0,1):
            src,dst=(c.l,c.r) if side==0 else (c.r,c.l)
            x0=src.fixed[0];o=dst.fixed[0]
            if len(o)>8 or len(x0)>maxbase+80:continue
            key=(side,c.q,o);arr=seen[key]
            for t1,x in reversed(arr):
                d=len(x0)-len(x)
                max_growth=24 if blocks in (1,3) else 32
                if not blocks<=d<=max_growth:continue
                for t0,y in reversed(arr):
                    if t0>=t1 or t1-t0>maxgap or len(x)-len(y)!=d or len(y)>maxbase:continue
                    slope=t-t1-(t1-t0)
                    if slope<0 or (blocks==2 and slope==0):continue
                    if blocks==1:
                        fs=(Tape((y[:p],y[p:]),(x[p:p+d],)) for p in range(len(y)+1)
                            if x==y[:p]+x[p:p+d]+y[p:] and x0==y[:p]+x[p:p+d]*2+y[p:])
                    elif blocks==2:fs=insertions(y,x,x0)
                    else:fs=insertions_k(y,x,x0,blocks,32)
                    for s in fs:
                        other=Tape.plain(o);f=Config(c.q,s,other) if side==0 else Config(c.q,other,s)
                        if f in dedup:continue
                        dedup.add(f);out.append((t0,f,t1-t0,slope))
            arr.append((t,x0))
    return sorted(out,key=lambda x:(x[0]+x[2],len(x[1].l.fixed[0])+len(x[1].r.fixed[0]),x[3]))

def solve(row,blocks=1,N=None):
    if N is None:N=1000 if blocks==1 else 2000
    tr=trace(row,N);cs=candidates(tr,blocks)
    limit=500 if blocks==1 else 1000
    for i,(t,f,base,slope) in enumerate(cs[:limit]):
        if not base or not slope:continue
        path=find_path(row,f,base,slope,5000 if blocks==1 else 15000,blocks)
        if path:return (t,f,base,slope,*path),len(cs),i
    return None,len(cs),min(limit,len(cs))

# Generalize the one-block emitter: each tape may contain several fixed
# and repeated pieces, but every repeat has the same symbolic exponent.
def word(xs): return '['+','.join('true' if x else 'false' for x in xs)+']'
def tape(t,k='k'):
    return '++'.join(x for x in sum(([word(f),f'rep {word(b)} ({k})'] for f,b in zip(t.fixed,t.blocks)),[])+[word(t.fixed[-1])] if x!='[]') or '[]'
def conf(c,k='k'):return f'⟨{c.q},{tape(c.l,k)},{tape(c.r,k)}⟩'

def alignment(name,a,b):
    if a==b:return f'theorem {name} (k : Nat) : ({tape(a)} : List Bool) = {tape(b)} := by rfl\n'
    steps=align(a,b);assert steps is not None
    s=f'theorem {name} (k : Nat) : ({tape(a)} : List Bool) = {tape(b)} := by\n  calc\n'
    for j,(x,y,i,forward) in enumerate(steps):
        z=x if forward else y;v=z.blocks[i][0]
        # Context comprises all tape pieces before this block and after its next fixed word.
        pre=Tape(z.fixed[:i+1],z.blocks[:i]);post=Tape(((),)+z.fixed[i+2:],z.blocks[i+1:])
        ex=f'rotateContext ({tape(pre)}) {word(z.blocks[i][1:])} {word(z.fixed[i+1][1:])} ({tape(post)}) {"true" if v else "false"} k'
        if not forward:ex=f'({ex}).symm'
        s+=f'    {tape(x) if j==0 else "_"} = {tape(y)} := by\n      simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using {ex}\n'
    return s

HEADER='''import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27LinearSweeps
open BB6Coverage BB6Coverage.Agent31Pump

theorem rotateOne (b : Bool) (P S : List Bool) (k : Nat) :
    rep (b::P) k ++ (b::S) = b :: (rep (P++[b]) k ++ S) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep,List.cons_append,List.append_assoc,List.nil_append,ih]

theorem rotateContext (A P S T : List Bool) (b : Bool) (k : Nat) :
    A ++ rep (b::P) k ++ (b::S) ++ T = A ++ [b] ++ rep (P++[b]) k ++ S ++ T := by
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [rotateOne]

'''

def emit(row,res,i):
    entry,f,base,slope,path,c,target=res;ns=f'R{i:03d}'
    s=f'namespace {ns}\ndef p : PartialMachine := fun s =>\n  match s.1.val,s.2 with\n'
    for j,a in enumerate(row):
        if a<0:continue
        out='none' if not a else f'some ⟨{"true" if (a-1)&2 else "false"},{"true" if (a-1)&1 else "false"},{(a-1)>>2}⟩'
        s+=f'  | {j//2},{"true" if j%2 else "false"} => some ({out})\n'
    s+='  | _,_ => none\n'
    s+=f'def family (k : Nat) : Z0 := {conf(f)}\n'
    s+=f'theorem first : run0 p {entry} ⟨0,[],[]⟩ = some (family 0) := by rfl\n'
    ops=[]
    for x,y,op in path:
        if op[0]=='step' and ops and ops[-1][2][0]=='step':
            z,_,oo=ops[-1];ops[-1]=(z,y,('step',oo[1]+1))
        else:ops.append((x,y,op))
    for j,(x,y,op) in enumerate(ops):
        if op[0]=='step':continue
        side,t,dp,sp,I,O,L,R=op;lp,rp=(sp,dp) if side=='L' else (dp,sp)
        lhs=f'⟨{x.q},{word(lp)}++'+(f'{word(I)}++L' if side=='L' else 'L')+f',{word(rp)}++'+(f'{word(I)}++R' if side=='R' else 'R')+'⟩'
        rhs=f'⟨{x.q},{word(lp)}++'+(f'{word(O)}++L' if side=='R' else 'L')+f',{word(rp)}++'+(f'{word(O)}++R' if side=='L' else 'R')+'⟩'
        s+=f'theorem atom{j} (L R : List Bool) : run0 p {t} {lhs} = some {rhs} := by rfl\n'
    s+=alignment('alignL',c.l,target.l)+alignment('alignR',c.r,target.r)
    s+=f'theorem growth (k : Nat) : run0 p ({base}+{slope}*k) (family k) = some (family (k+1)) := by\n'
    times=[]
    for j,(x,y,op) in enumerate(ops):
        if op[0]=='step':
            t=op[1];times.append(str(t));s+=f'  have h{j} : run0 p {t} {conf(x)} = some {conf(y)} := by rfl\n'
        else:
            side,t,dp,sp,I,O,L,R=op;lp,rp=(sp,dp) if side=='L' else (dp,sp)
            tailL,tailR=(R,L) if side=='L' else (L,R)
            times.append(f'{t}*k');s+=f'  have h{j} : run0 p ({t}*k) {conf(x)} = some {conf(y)} := by\n    simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using sweep{side} p {x.q} {word(lp)} {word(rp)} {word(I)} {word(O)} {t} atom{j} k ({tape(tailL)}) ({tape(tailR)})\n'
    ex='h0'
    for j in range(1,len(ops)):ex=f'join0 ({ex}) h{j}'
    s+=f'  have H := {ex}\n'+('  rw [alignL k] at H\n' if c.l!=target.l else '')+('  rw [alignR k] at H\n' if c.r!=target.r else '')
    s+=f'  simpa only [family,rep,List.append_assoc,List.cons_append,List.nil_append,show {"+".join(times)}={base}+{slope}*k by omega] using H\n'
    s+=f'theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=\n  never_of_growth p family {entry} (fun k => {base}+{slope}*k) first (by intro k; omega) growth m hm\n#print axioms growth\n#print axioms never\nend {ns}\n\n'
    return s
