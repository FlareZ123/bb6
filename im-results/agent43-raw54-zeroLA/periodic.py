# Adapted from Agent18's emit_periodic.py and emit_trace_learn.py.
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import sys,json,os
A='BB6.Agent4Automata'

def mkpush(periods,repeat,mod,maxbits=128):
    specs=[]
    for p in periods:
        k=repeat+mod;mask=(1<<p)-1;full=(1<<(p*k))-1
        specs.append((p,mask,full,full//mask,p*mod,p*k))
    @lru_cache(maxsize=50000)
    def f(x,b):
        z=x*2+b
        for p,mask,full,factor,drop,length in specs:
            if z.bit_length()>=length and z&full == (z&mask)*factor:
                z >>= drop
                break
        if z.bit_length()>maxbits:raise ValueError('growth')
        return z
    return f

def blockpush(k,delay,mode):
    @lru_cache(maxsize=20000)
    def f(x,b):
        if x==0:return (1,1,0,0,0) if b else 0
        n,s,phase,seen,z=x;s=(s<<1)|b;n+=1
        if n>delay+k:
            a=(s>>(n-k))&((1<<k)-1);n-=k;s&=(1<<n)-1
            assert mode==0
            seen|=1<<a;phase=(phase+1)%2
        return n,s,phase,seen,z
    return f


def check(p,lp,rp,cap=150000):
    f=[lp,rp];T=[[0],[0]];ids=[{0:0},{0:0}];D=[{},{}];E=[defaultdict(set),defaultdict(set)];wait=[defaultdict(list),defaultdict(list)]
    for e in E:e[0].add((0,0))
    seen={(0,0,0,0)};todo=list(seen)
    def add(z):
        if z not in seen:
            if p[2*z[0]+z[1]]=='---':raise ValueError('hole')
            seen.add(z);todo.append(z)
            if len(todo)>cap:raise ValueError('cap')
    def pop(z,e,j):
        q,a,l,r=z;b,k=e;m=p[2*q+a];s=ord(m[2])-65
        add((s,b,j,k) if m[1]=='R' else (s,b,k,j))
    for z in todo:
        q,a,l,r=z;m=p[2*q+a];w=int(m[0]);d=int(m[1]=='L');x=(l,r)[d];y=(l,r)[1-d]
        if (x,w) not in D[d]:
            state=f[d](T[d][x],w)
            if state not in ids[d]:ids[d][state]=len(T[d]);T[d].append(state)
            D[d][x,w]=ids[d][state]
        j=D[d][x,w];e=(w,x)
        if e not in E[d][j]:
            E[d][j].add(e)
            for zz,k in wait[d][j]:pop(zz,e,k)
        wait[1-d][y].append((z,j))
        for e in E[1-d][y]:pop(z,e,j)
    return len(seen),*[ [D[d].get((k,b),0) for k in range(len(T[d])) for b in (0,1)] for d in (0,1)]


def parse(t):
    t=t.replace('_','');return tuple(t[i:i+3] for i in range(0,36,3))

def replay(p,ds,cap=150000):
    T=[[0],[0]];ids=[{0:0},{0:0}];D=[{},{}];E=[defaultdict(set),defaultdict(set)];wait=[defaultdict(list),defaultdict(list)]
    for e in E:e[0].add((0,0))
    seen={(0,0,0,0)};todo=list(seen)
    def add(z):
        if z not in seen:
            assert p[2*z[0]+z[1]]!='---'
            seen.add(z);todo.append(z);assert len(todo)<=cap
    def pop(z,e,j):
        q,a,l,r=z;b,k=e;m=p[2*q+a];s=ord(m[2])-65
        add((s,b,j,k) if m[1]=='R' else (s,b,k,j))
    for z in todo:
        q,a,l,r=z;m=p[2*q+a];assert m!='---';w=int(m[0]);d=int(m[1]=='L');x=(l,r)[d];y=(l,r)[1-d]
        if (x,w) not in D[d]:
            state=ds[d][2*T[d][x]+w]
            if state not in ids[d]:ids[d][state]=len(T[d]);T[d].append(state)
            D[d][x,w]=ids[d][state]
        j=D[d][x,w];e=(w,x)
        if e not in E[d][j]:
            E[d][j].add(e)
            for zz,k in wait[d][j]:pop(zz,e,k)
        wait[1-d][y].append((z,j))
        for e in E[1-d][y]:pop(z,e,j)
    return True,len(seen),E,seen,D,T

def trie(xs):
    if not xs:return '.empty'
    if xs==[0]:return '.leaf'
    return '(.branch '+trie([x//2 for x in xs if x%2==0])+' '+trie([x//2 for x in xs if x%2]) + ')'

def emit(i,t,dls,drs,n,compressor=None):
    p=parse(t);ok,n2,E,S,D,T=replay(p,[dls,drs]);assert ok and n2==n,(i,n,n2)
    if compressor is not None:ok,n2,E,S,D,T=compressor(p,(ok,n2,E,S,D,T))
    bit=lambda x:str(bool(x)).lower()
    def stack(d):
        es=','.join('['+','.join(f'({bit(b)},{j})' for b,j in sorted(E[d][k]))+']' for k in range(len(T[d])))
        ps=','.join(f'({D[d].get((k,0),0)},{D[d].get((k,1),0)})' for k in range(len(T[d])))
        return f'⟨#[{es}],#[{ps}]⟩'
    rows=[trie(sorted(r+len(T[1])*l for q,a,l,r in S if 2*q+a==j)) for j in range(12)]
    codes=[24 if s=='---' else 4*(ord(s[2])-65)+2*int(s[0])+int(s[1]=='R') for s in p]
    lines=[f'namespace M{i}',f'def table : PartialMachine := FAR.fromCodes {codes}',f'def cert : {A}.Cert := ⟨{stack(0)},{stack(1)},#[{",".join(rows)}]⟩']
    for j in range(12):
        q,a=j//2,bit(j%2)
        lines.append(f'theorem row{j} : ({A}.row cert ({q}:Fin 6) {a}).all (fun i => {A}.stateStepOK table cert ({q}:Fin 6) {a} (i/cert.right.edges.size) (i%cert.right.edges.size)) = true := by decide')
    lines.append(f'theorem rows_checked : (List.finRange 6).all (fun q => BB6.Agent1NGram.bits.all (fun a => ({A}.row cert q a).all (fun i => {A}.stateStepOK table cert q a (i/cert.right.edges.size) (i%cert.right.edges.size)))) = true := by\n  simp [BB6.Agent1NGram.bits,List.finRange,'+','.join(f'row{j}' for j in range(12))+']')
    lines.append(f'theorem checked : {A}.check table cert = true := by\n  unfold {A}.check\n  rw [rows_checked]\n  rfl')
    lines.append(f'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := {A}.never table cert checked m hm\n#print axioms never\nend M{i}')
    return '\n'.join(lines)


def search(t):
 p=parse(t)
 for d in range(1,10):
  for r in range(1,5):
   for m in range(1,4):
    f=mkpush([d],r,m,96)
    try:return ('p',[d,r,m],check(p,f,f,12000))
    except ValueError:pass
 for d in range(1,5):
  for r in range(1,10):
   f=blockpush(d,r,0)
   try:return ('b',[d,r],check(p,f,f,12000))
   except ValueError:pass
 return None

if __name__=='__main__':
 compressor=None
 if os.environ.get('RAW54_COMPRESS')=='1':
  from quotient import compress as compressor
 prefix=sys.argv[2];out=Path(prefix);out.mkdir(exist_ok=True)
 found=[];missing=[]
 for i,l in enumerate(open(sys.argv[1])):
  t=l.split()[0];r=search(t)
  if r:
   kind,args,(n,dl,dr)=r;print(i,'FOUND',kind,args,n,t,flush=True);found.append([i,t,kind,args,n]);mod=f'Raw54ZeroLA{prefix}Period{i:03}';ns='BB6.Agent43.'+mod
   (out/(mod+'.lean')).write_text('import TwoSidedAutomata\nimport FARCheck\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace '+ns+'\nopen BB6Coverage\n'+emit(i,t,dl,dr,n,compressor=compressor)+'\nend '+ns+'\n')
  else:print(i,'OPEN',t,flush=True);missing.append(l)
  (out/'specs.json').write_text(json.dumps(found,indent=2));(out/'remaining.open').write_text(''.join(missing))
