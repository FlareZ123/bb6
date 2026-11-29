"""Generate a kernel-checkable exact path to Raw139 F0=0RC/A1=0RD's B1 hole.

Run python3 generate_exact.py [output path]. The generator is untrusted:
Lean verifies all primitive blocks, all inductive exact-cost batches, and
all consecutive configurations. No native_decide or trillion-step replay.
"""
from pathlib import Path
import json
import sys

TABLE = [7,13,11,24,14,21,3,16,12,11,9,17]
MAP = {'O':'111','Z':'001','Q':'110101','S':'110111'}

def step(s,l,r):
    c=TABLE[2*s+int(l[0] if l else '0')]
    if c==24:return None
    w=str(c>>1&1);s=c>>2
    if c&1:return s,(r[:1] or '0')+w+l[1:],r[1:]
    return s,l[1:],w+r

def bits(w):return ''.join(MAP[c] for c in w)

def parse(w):
    out=''
    while w:
        a=next(((c,k) for c,k in MAP.items() if w.startswith(k)),None)
        if not a:return None
        out+=a[0];w=w[len(a[1]):]
    return out

def split(w):
    k=next((i for i,c in enumerate(w) if c not in 'OZ'),len(w))
    return w[:k],w[k:]

def val(w):return sum((c=='O')<<i for i,c in enumerate(w))
def digits(v,n):return ''.join('O' if v>>i&1 else 'Z' for i in range(n))

def valid(w):
    return (w and w.endswith('S') and len(w)>1 and w[0] in 'OQ'
            and all(x.startswith('O') or not x for x in w[:-1].split('Q'))
            and w[-2]!='Q')

def cap(w):
    if w.startswith('Q'):return cap(w[1:])//4
    assert w.startswith('O'),w
    a,b=split(w[1:]);n=len(a);v=val(a);x=(1<<n)-1-v
    if b=='S':return x
    assert b.startswith('Q'),w
    return x+(1<<n)*(cap(b[1:])//2)

def advance_cost(w,N):
    assert 0<=N<=cap(w),(w,N,cap(w))
    if not N:return w,0
    if w.startswith('Q'):
        u,c=advance_cost(w[1:],4*N);return 'Q'+u,54*N+c
    a,b=split(w[1:]);n=len(a);v=val(a);x=v+N;c,vnew=divmod(x,1<<n)
    low=26*N+12*sum((x>>i)-(v>>i) for i in range(1,n+1))+20*c
    a=digits(vnew,n)
    if b=='S':
        assert not c
        return 'O'+a+b,low
    u,d=advance_cost(b[1:],2*c);return 'O'+a+'Q'+u,low+d

def lit(s):return json.dumps(s)
def wlit(w):return f'(bits {lit(bits(w))})'
def blit(r):return f'(bits {lit(r)})'
def cfg(z):
    s,l,r=z;return f'(cfg {s} {lit(l)} {lit(r)})'
def df(w,r):return (3,'101'+bits(w),r)
def ff(w,r):return (5,'001'+bits(w),r)

def chainOE(w,n):
    if not n:return f'(Chain.nil (P := OE) {wlit(w)})',0,w
    assert w[0]!='S'
    if w[0]=='Q':
        e,t,u=chainE(w[1:],2*n)
        return f'(Chain.pairQ (n := {n}) {e})',t+46*n,'Q'+u
    b=w[0]=='O';k,bit=divmod(n+b,2)
    e,t,u=chainOE(w[1:],k)
    name=('evenO' if b else 'evenZ') if n%2==0 else ('oddO' if b else 'oddZ')
    t+=38*(n//2)+(12 if b else 26)*(n%2)
    return f'(Chain.{name} (n := {n//2}) {e})',t,('O' if bit else 'Z')+u

def chainE(w,n):
    if not n:return f'(Chain.nil (P := E) {wlit(w)})',0,w
    if w[0]=='Q':
        e,t,u=chainE(w[1:],4*n)
        return f'(Chain.quad (n := {n}) {e})',t+54*n,'Q'+u
    assert w[0]=='O'
    e,t,u=chainOE(w[1:],n)
    return f'(Chain.liftE {e})',t,'O'+u

class Cert:
    def __init__(self):
        self.edges=[];self.z=(0,'','');self.time=0
    def edge(self,z,t,p):
        assert t>0
        self.edges.append((self.z,z,t,p));self.z=z;self.time+=t
    def primitive(self,t):
        z=self.z
        for _ in range(t):
            z=step(*z);assert z is not None
        self.edge(z,t,'by decide')
    def e(self,w,r):
        assert self.z==df(w,r)
        e,t,u=chainE(w,1)
        assert (u,t)==advance_cost(w,1)
        self.edge(ff(u,r),t,f'(Chain.one {e}) {blit(r)}')
        return u
    def push(self,m,u,r):
        assert self.z==df('O'*m+'Q'+u,r)
        self.edge(df(u,'00'+'111'*m+'1100'+r),9*m+10,
                  f'dPush {m} {wlit(u)} {blit(r)}')
    def over(self,w,r):
        assert self.z==df(w,r) and cap(w)==0
        if w[0]=='Q':
            u=w[1:];k=cap(u);assert k<4
            self.push(0,u,r)
            frames=['001100','000000','001110','000010']
            for i in range(k):
                u=self.e(u,frames[i]+r);self.primitive([10,16,10][i])
                assert self.z==df(u,frames[i+1]+r)
            self.over(u,frames[k]+r);return
        a,b=split(w[1:]);assert set(a)<=set('O');m=len(a)+1
        if b=='S':
            self.edge((5,'10111','00'+'111'*m+'1100'+r),
                      22+9*m,f'dOverflow {m} {blit(r)}')
            return
        assert b[0]=='Q';u=b[1:];k=cap(u);assert k<2
        self.push(m,u,r);rr='00'+'111'*m+'1100'+r
        if k:
            u=self.e(u,rr);self.primitive(10);rr='0000'+'111'*m+'00'+r
        self.over(u,rr)
    def boundary(self,w):
        assert self.z==ff(w,'')
        self.primitive(16);r='00111'
        for i in range(2):
            if cap(w)==0:
                self.over(w,r);return None
            w=self.e(w,r)
            if i==0:
                self.primitive(10);r='00001'
        self.primitive(8);assert self.z==ff('Q'+w,'');return 'Q'+w
    def recover(self):
        for _ in range(100000):
            s,l,r=self.z
            if s==5 and l.startswith('001'):
                w=parse(l[3:])
                if valid(w):
                    if not r:return w
                    if r.startswith('0011') or r.startswith('00000'):
                        self.primitive(10 if r.startswith('0011') else 16)
                        r=self.z[2]
                        if cap(w):self.e(w,r)
                        else:self.over(w,r)
                        continue
            if s==3 and l.startswith('101'):
                w=parse(l[3:])
                if valid(w):
                    if cap(w):self.e(w,r)
                    else:self.over(w,r)
                    continue
            if step(*self.z) is None:return None
            self.primitive(1)
        raise RuntimeError('recovery limit')
    def compress(self):
        edges=[]
        for a,b,t,p in self.edges:
            if p=='by decide' and edges and edges[-1][3]=='by decide' and edges[-1][2]+t<=256:
                aa,bb,tt,pp=edges.pop();assert bb==a
                edges.append((aa,b,tt+t,p))
            else:edges.append((a,b,t,p))
        self.edges=edges
    def emit(self,path):
        self.compress()
        out=['import ZeroRCBatch','set_option autoImplicit false',
             'set_option maxRecDepth 1000000','set_option maxHeartbeats 0',
             'namespace BB6.Agent14F0ZeroRCRecursive',
             'open BB6Coverage BB6Coverage.Agent31Pump',
             "def bits (s : String) : List Bool := s.toList.map (· == '1')",
             'def cfg (q : Fin 6) (l r : String) : Z0 := ⟨q,bits l,bits r⟩']
        out += [f'def c{i} : Z0 := {cfg(z)}'
                for i,z in enumerate([self.edges[0][0]]+[e[1] for e in self.edges])]
        for i,(a,b,t,p) in enumerate(self.edges):
            out.append(f'theorem e{i} : run0 ctr {t} c{i} = some c{i+1} := {p}')
        def tree(i,j):
            if j-i==1:return f'e{i}',self.edges[i][2]
            k=(i+j)//2;a,t=tree(i,k);b,u=tree(k,j);name=f'j{i}_{j}'
            out.append(f'theorem {name} : run0 ctr {t+u} c{i} = some c{j} := join0 {a} {b}')
            return name,t+u
        name,t=tree(0,len(self.edges));assert t==self.time
        out += [f'theorem exact_hole : run0 ctr {self.time} ⟨0,[],[]⟩ = some c{len(self.edges)} := {name}',
                f'theorem final_slot : c{len(self.edges)}.q = 1 ∧ c{len(self.edges)}.l.headD false = true := by decide',
                f'theorem final_undefined : step0 ctr c{len(self.edges)} = none := by decide',
                '#print axioms exact_hole','#print axioms final_slot','#print axioms final_undefined',
                'end BB6.Agent14F0ZeroRCRecursive']
        Path(path).write_text('\n'.join(out)+'\n')
        print('edges',len(self.edges),'bytes',Path(path).stat().st_size,'time',self.time,'final',self.z)

if __name__=='__main__':
    c=Cert();c.primitive(53);w='OS';assert c.z==ff(w,'')
    for j in range(1000):
        print('boundary',j,c.time,w)
        v=c.boundary(w)
        if v is None:
            print('overflow',c.time)
            v=c.recover()
            print('recovery',c.time,v)
            if v is None:break
        w=v
    assert c.time==1191389403577 and c.z[0]==1 and c.z[1].startswith('1')
    assert step(*c.z) is None
    c.emit(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('ZeroRCExact.lean'))
