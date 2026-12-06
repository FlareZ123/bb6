#!/usr/bin/env python3
"""Exact finite crossing-language tests; a LIMIT is not a nonhalting proof."""
import argparse, collections, json, time
from collections import deque, defaultdict
M=[(1,1,1),None,(1,1,2),(1,1,4),(0,1,3),(1,-1,3),
   (0,-1,3),(1,-1,4),(1,1,5),(0,-1,4),(0,1,2),(0,1,0)]
def validrow(l,x,y,r):
    if not l:return not r and x==y
    if len(l)%2 or len(r)%2:return False
    q=ord(l[0])-65;il=1;ir=0
    for _ in range((len(l)+len(r))//2+1):
        a=M[2*q+x]
        if a is None:return False
        x,d,q=a
        if d<0:
            if il>=len(l) or ord(l[il])-65!=q:return False
            il+=1
            if il==len(l):return ir==len(r) and x==y
            q=ord(l[il])-65;il+=1
        else:
            if ir>=len(r) or ord(r[ir])-65!=q:return False
            ir+=1
            if ir>=len(r):return False
            q=ord(r[ir])-65;ir+=1
    return False
def load(prefix):
    with open(prefix+'.rows') as f:
        n,m,e=map(int,f.readline().split())
        H=[f.readline().strip().replace('-','') for _ in range(n)]
        R=[tuple(map(int,f.readline().split())) for _ in range(m)]
    assert H[:2]==['','EE']
    assert all(validrow(H[l],x,y,H[r]) for l,x,y,r in R)
    return H,R,e
def minimize(A):
    N=len(A);A=[(a if a>=0 else N,b if b>=0 else N,c) for a,b,c in A]+[(N,N,0)]
    P=[c for a,b,c in A]
    while True:
        ids={};Q=[]
        for a,b,c in A:Q.append(ids.setdefault((c,P[a],P[b]),len(ids)))
        if Q==P:break
        P=Q
    B=[None]*len(ids)
    for i,(a,b,c) in enumerate(A):B[P[i]]=(P[a],P[b],c)
    return B,P[0],P[-1]
class Local:
    def __init__(self,k):
        self.k=k;self.mask=(1<<k)-1;self.A=[[-1,-1,0]];self.ids={1:0}
    def nxt(self,v,x):
        return ((1<<self.k)|((v<<1|x)&self.mask)) if v&(1<<self.k) else v<<1|x
    def add(self,w):
        v=1;p=0
        for i,c in enumerate(w+'0'*(self.k+1)):
            if i>=len(w):self.A[p][2]=1
            x=int(c);u=self.nxt(v,x)
            if u not in self.ids:self.ids[u]=len(self.A);self.A.append([-1,-1,0])
            q=self.ids[u];self.A[p][x]=q;p=q;v=u
        self.A[p][2]=1
    def dfa(self):return minimize(self.A)
def accepts(D,w):
    A,p,s=D
    for c in w:p=A[p][int(c)]
    return bool(A[p][2])
def setup(H,R):
    T=[[[],[]] for _ in H];rev=[[] for _ in H]
    for l,x,y,r in R:
        T[l][x].append((y,r))
        if x==0:rev[r].append(l)
    zero={0};q=deque([0])
    while q:
        u=q.popleft()
        for v in rev[u]:
            if v not in zero:zero.add(v);q.append(v)
    Z=sum(1<<i for i in zero)
    masks=[[sum(1<<j for j in set(r for y,r in T[i][x])) for x in range(2)] for i in range(len(H))]
    return T,Z,masks
def witness(seen,u):
    w=''
    while seen[u] is not None:u,x=seen[u];w=str(x)+w
    return w
def domain(D,TZ,limit=500000):
    A,start,sink=D;T,Z,masks=TZ
    root=(start,2);seen={root:None};Q=deque([root])
    while Q:
        p,S=Q.popleft()
        if A[p][2] and not S&Z:return False,len(seen),witness(seen,(p,S))
        for x in range(2):
            q=A[p][x]
            if q==sink:continue
            U=0;ss=S
            while ss:
                b=ss&-ss;ss-=b;U|=masks[b.bit_length()-1][x]
            v=(q,U)
            if v not in seen:seen[v]=((p,S),x);Q.append(v)
        if len(seen)>limit:return None,len(seen),None
    return True,len(seen),None
def image(D,E,TZ,limit=500000):
    A,a,sa=D;B,b,sb=E;T,Z,masks=TZ
    root=(a,B[b][0],1);seen={root:None};Q=deque([root])
    while Q:
        p,q,h=Q.popleft()
        if h==0 and A[p][2] and not B[q][2]:
            w='';v='';u=(p,q,h)
            while seen[u] is not None:u,x,y=seen[u];w=str(x)+w;v=str(y)+v
            return False,len(seen),(w,'0'+v)
        for x in range(2):
            j=A[p][x]
            if j==sa:continue
            for y,g in T[h][x]:
                k=B[q][y];v=(j,k,g)
                if v not in seen:seen[v]=((p,q,h),x,y);Q.append(v)
        if len(seen)>limit:return None,len(seen),None
    return True,len(seen),None
def simfront(w,limit=1000000):
    tape={i:int(c) for i,c in enumerate(w) if c=='1'};p=0;q=4
    hist=defaultdict(list);mx=0
    for t in range(limit):
        v=tape.get(p,0);a=M[2*q+v]
        if a is None:return 'hole',t,p,None,None
        y,d,q=a;tape[p]=y;pp=p+d;hist[min(p,pp)].append(chr(65+q));p=pp;mx=max(mx,p)
        if p<0:
            end=max(mx,len(w)-1)
            rows=[('EE' if j==0 else ''.join(hist[j-1]),int(w[j]) if j<len(w) else 0,
                   tape.get(j,0),''.join(hist[j])) for j in range(end+1)]
            out='0'+''.join(str(tape.get(j,0)) for j in range(end+1))
            return ('returnE' if q==4 else 'returnOther',t+1,p,out,rows)
    return 'timeout',limit,p,None,None
def preimage(D,TZ,limit=200000):
    """For zero-padding-invariant D, exact padded frontier preimage."""
    A,a,sink=D;T,Z,masks=TZ
    root=(1,A[a][0]);ids={root:0};nodes=[root];edges=[];rev=[];acc=[]
    for h,q in nodes:
        e=[[],[]]
        for x in range(2):
            for y,g in T[h][x]:
                b=A[q][y]
                if b==sink:continue
                v=(g,b)
                if v not in ids:ids[v]=len(nodes);nodes.append(v)
                e[x].append(ids[v])
        edges.append([list(set(f)) for f in e]);rev.append([])
        if h==0 and A[q][2]:acc.append(ids[h,q])
        if len(nodes)>limit:return None,('product-limit',len(nodes))
    for i,(l,r) in enumerate(edges):
        for j in l:rev[j].append(i)
    good=set(acc);Q=deque(acc)
    while Q:
        i=Q.popleft()
        for j in rev[i]:
            if j not in good:good.add(j);Q.append(j)
    rev2=[[] for _ in nodes]
    for i,(l,r) in enumerate(edges):
        for j in l+r:rev2[j].append(i)
    live=set(acc);Q=deque(acc)
    while Q:
        i=Q.popleft()
        for j in rev2[i]:
            if j not in live:live.add(j);Q.append(j)
    if 0 not in live:return ([(0,0,0)],0,0),('empty',len(nodes))
    mm=[[sum(1<<j for j in f if j in live) for f in e] for e in edges]
    gmask=sum(1<<j for j in good)
    ids2={1:0};ss=[1];a2=[]
    for S in ss:
        nxt=[0,0];s=S
        while s:
            bit=s&-s;s-=bit;i=bit.bit_length()-1
            nxt[0]|=mm[i][0];nxt[1]|=mm[i][1]
        q=[]
        for U in nxt:
            if U not in ids2:ids2[U]=len(ss);ss.append(U)
            q.append(ids2[U])
        a2.append((*q,int(bool(S&gmask))))
        if len(ss)>limit:return None,('subset-limit',len(nodes),len(ss))
    out=minimize(a2)
    return out,('ok',len(nodes),len(ss),len(out[0]))
def main():
    p=argparse.ArgumentParser()
    p.add_argument('prefix');p.add_argument('-k',type=int,default=16)
    p.add_argument('--mod',type=int,default=1);p.add_argument('--iters',type=int,default=0)
    p.add_argument('--seconds',type=int,default=30);p.add_argument('--preimage',type=int,default=0)
    p.add_argument('--limit',type=int,default=150000);p.add_argument('--certificate')
    a=p.parse_args();H,R,e=load(a.prefix);R=set(R);ids={h:i for i,h in enumerate(H)}
    print('verified rows',len(R),'histories',len(H),'frontiers',e,flush=True)
    if a.preimage:
        D=([(0,0,1),(1,1,0)],0,1);tz=setup(H,R)
        for i in range(a.preimage):
            D,stat=preimage(D,tz,a.limit)
            print('preimage',i+1,stat,'seed',accepts(D,'001') if D else None,flush=True)
            if D is None:break
        return
    L=[Local(a.k) for _ in range(a.mod)]
    with open(a.prefix+'.words') as f:
        for i,w in enumerate(f):L[i%a.mod].add(w.strip())
    assert accepts(L[0].dfa(),'001')
    t=time.monotonic();counts=collections.Counter()
    for i in range(a.iters+1):
        ds=[l.dfa() for l in L];tz=setup(H,R);ok=True
        for ph in range(a.mod):
            nxt=(ph+1)%a.mod;d=domain(ds[ph],tz,a.limit)
            if not d[0]:
                if d[0] is None:print('domain limit',d);return
                w=d[2];kind,steps,pos,v,rr=simfront(w,100000)
                counts[kind]+=1
                if kind!='returnE':
                    print('prepared counterexample',ph,i,w,kind,steps,pos,dict(counts));return
                if i==a.iters:print('domain witness',ph,d,kind,steps);return
                def hid(h):
                    if h not in ids:ids[h]=len(H);H.append(h)
                    return ids[h]
                n=len(R)
                for l,x,y,r in rr:
                    assert validrow(l,x,y,r)
                    R.add((hid(l),x,y,hid(r)))
                assert len(R)>n
                L[nxt].add(v.rstrip('0') or '0');ok=False;break
            im=image(ds[ph],ds[nxt],tz,a.limit)
            if not im[0]:
                if im[0] is None:print('image limit',im);return
                if i==a.iters:print('image witness',ph,im);return
                w,v=im[2];counts['image']+=1
                L[nxt].add(v.rstrip('0') or '0');ok=False;break
        if ok:
            # Local accepts are zero-padding closed by construction.
            # Explicit finite check before exporting a proof candidate.
            assert all(not c or D[0][j][2] for D in ds for j,_,c in D[0])
            print('FINITE CERTIFICATE',i,dict(counts))
            if a.certificate:
                with open(a.certificate,'w') as f:json.dump(dict(H=H,R=sorted(R),D=ds,seed='001'),f)
            return
        if i%100==99:print('step',i,dict(counts),[len(d[0]) for d in ds],len(H),len(R),flush=True)
        if time.monotonic()-t>a.seconds:break
    print('LIMIT',i,dict(counts),len(H),len(R))
if __name__=='__main__':main()
