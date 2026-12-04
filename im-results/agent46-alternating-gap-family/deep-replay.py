"""Big-integer canonical RLE simulator with signed borrowing.
Port of section-rle.js and borrowed-counters.js. Six standard variants only.
Usage: python deep-replay.py 0RE 100000 1000000 1000 out.json
All reported counts are finite computational evidence.
"""
from collections import Counter
import json,sys,time,hashlib

def join(*ps):
    out=[]
    for p in ps:
        for g,n in p:
            if n<0:raise ValueError((g,n))
            if n:
                if out and out[-1][0]==g:out[-1]=(g,out[-1][1]+n)
                else:out.append((g,n))
    return tuple(out)

def step(f,G):
    i=0;rem=G[0][1] if G else 0; V=[];vl=0;cost=0;gate=Counter();delta=0;pre=[]
    def push(A,s,n=1):
        if n:
            assert n>0
            if A and A[-1][0]==s:A[-1]=(s,A[-1][1]+n)
            else:A.append((s,n))
    def peek():return G[i][0] if i<len(G) else None
    def pop():
        nonlocal i,rem
        g=peek()
        if g is not None:
            rem-=1
            if not rem:
                i+=1;rem=G[i][1] if i<len(G) else 0
        return g
    def run():
        nonlocal i,rem
        n=rem
        if n:i+=1;rem=G[i][1] if i<len(G) else 0
        return n
    def v(s,n=1):
        nonlocal vl
        push(V,s,n);vl+=n
    v(1)
    while True:
        g=peek()
        if g==3:
            n=run();v(1,2*n);cost+=4*n;continue
        g=pop();t=peek()
        if g==2:
            k=0
            if t==1:k=run();t=peek();v(1,k)
            if t==0:
                pop();v(1);v(2);cost+=9+4*k
                if peek()==0:pop();continue
                delta=-1;a=1;break
            v(1,3);cost+=8+4*k
            if t==2:pop();continue
            delta=-3;a=1;break
        if g==0:a=2;cost+=3;break
        if g is None or g>=4:
            if g is not None:pre.append(g-4)
            v(1,2);a=1;cost+=4;break
        assert g==1
        if t==0:return None,cost+3,gate
        gate[t if t is not None else -1]+=1
        if f=='0RB':delta=1;a=2;cost+=7;break
        if f in ('0RE','1LB'):
            if f=='1LB' and t==1:pop();delta=3;a=2;cost+=9;break
            delta=-1;v(1);a=2;cost+=5 if f=='0RE' else 7;break
        if f=='1LA':
            v(1,2);cost+=4
            if t==1:pop();continue
            delta=-2;a=1;break
        if f=='1RA':delta=-1;pre.append(0)
        assert f in ('0RA','1RA')
        v(1);a=1;cost+=4;break
    O=[];pending=0;even=vl%2==0
    if even:push(O,2);push(O,0);cost+=18
    else:cost+=6
    def pair(b,c):
        nonlocal cost
        if b==1:push(O,c+2);cost+=c+5
        else:push(O,2);push(O,c);cost+=c+14
    for j,(s,nn) in enumerate(V):
        n=nn-(1 if even and j==0 else 0)
        if pending and n:pair(pending,s);pending=0;n-=1
        pairs=n//2
        if pairs:
            if s==1:push(O,3,pairs);cost+=6*pairs
            else:push(O,2,2*pairs);cost+=16*pairs
        if n%2:pending=s
    assert pending
    if pending==1:push(O,a+1);cost+=a+4
    else:push(O,2);push(O,a-1);cost+=a+13
    for s in pre:push(O,s)
    if delta and peek() is not None:push(O,pop()+delta)
    if i<len(G):
        push(O,G[i][0],rem)
        for s,n in G[i+1:]:push(O,s,n)
    return tuple(O),cost,gate

def classify(G):
    if G is None:return 'halt'
    if G[0][0]>=3:return 'odd'
    assert G[:2]==((2,1),(0,1)),G
    return 'even'

def lead(G):return G[0][1] if G and G[0][0]==3 else 0

def shift(G,h):
    n=lead(G)
    return join(((3,n+h),),G[1:] if n else G)

def prefix(G):
    n=lead(G);i=int(n>0)
    if len(G)>i+2 and G[i:i+2]==((2,1),(0,1)) and G[i+2][0]>0:
        return n,*G[i+2],G[i+3:]

def odd(f,G,L,stats,B=None,dep=0):
    r=0;cost=0;gates=Counter();stats['depth']=max(stats['depth'],dep)
    while r<L:
        if stats['calls']>=stats['budget']:return G,r,cost,gates,'budget'
        n=lead(G);room=None if B is None else B-3*r+n
        if room is not None and room<1:return G,r,cost,gates,'deficit'
        if G[int(n>0):]==((2,1),(0,1)):
            return G,r,cost,gates,'ray'
        p=prefix(G)
        if p and p[1]==3 and L-r>=5:
            n,g,m,U=p;cap=(L-r)//5
            if room is not None:cap=min(cap,room//9)
            if cap>0:
                H,k,c,gs,stop=odd(f,U,cap,stats,m,dep+1)
                if k:
                    G=join(((3,n+6*k),(2,1),(0,1)),shift(H,m-3*k))
                    r+=5*k;cost+=c+k*(50*n+10*m+254)+135*k*(k-1)
                    gates.update(gs);stats['wraps']+=1;stats['wrapped']+=5*k
                    if stop=='budget':return G,r,cost,gates,'budget'
                    continue
                if stop=='budget':return G,r,cost,gates,'budget'
                if stop=='ray':
                    k=min(cap,(m+lead(H))//2)
                    if k:
                        hn=lead(H);H=join(((3,hn+k),(2,1),(0,1)),())
                        c=k*(35+10*hn)+5*k*(k-1)
                        G=join(((3,n+6*k),(2,1),(0,1)),shift(H,m-3*k))
                        r+=5*k;cost+=c+k*(50*n+10*m+254)+135*k*(k-1)
                        stats['wraps']+=1;stats['wrapped']+=5*k
                        continue
        if p:
            n,g,m,U=p;k=min(g,L-r)
            if room is not None:k=min(k,room//2)
            if not k:return G,r,cost,gates,'deficit'
            G=join(((3,n+k),(2,1),(0,1),(g-k,1),(g,m-1)),U)
            cost+=10*n*k+5*k*(k-1)+35*k;r+=k;stats['countdowns']+=1;continue
        stats['calls']+=1;H,c,gs=step(f,G);kind=classify(H)
        if kind!='odd':return G,r,cost,gates,kind
        if B is not None and B-3*(r+1)+lead(H)<0:return G,r,cost,gates,'deficit'
        G=H;r+=1;cost+=c;gates.update(gs)
    return G,r,cost,gates,'limit'

def drive(f,max_even=100000,budget=1000000,exp=1000,save=None):
    G=((2,1),(0,1),(2,1));r=0;c=32;gates=Counter();stats=Counter(budget=budget);target=10**exp;start=time.time();records=[];maxdepth=0;even=0
    for i in range(max_even):
        H,k,d,gs,s=odd(f,G,target-r,stats)
        r+=k;c+=d;gates.update(gs)
        if s not in ('even','halt'):
            G=H;break
        G,d,gs=step(f,H);stats['calls']+=1;c+=d;gates.update(gs)
        if G is None:s='halt';break
        r+=1;even+=1
        if i<100 or len(G)>maxdepth or i%100==99:
            records.append(dict(even=even,r=str(r),cost=str(c),G=G,odd=str(k),calls=stats['calls'],gates=dict(gates)))
        maxdepth=max(maxdepth,len(G))
        if i%500==499:print(f,'even',even,'returns digits',len(str(r)),'calls',stats['calls'],'blocks',len(G),'seconds',round(time.time()-start,1),flush=True)
        if r>=target or stats['calls']>=budget:break
    receipt=dict(f=f,completed_even=even,returns=str(r),primitive_cost=str(c),calls=stats['calls'],stop=s,gates=dict(gates),endpoint_sha256=hashlib.sha256(json.dumps(G,separators=(',',':')).encode()).hexdigest(),blocks=len(G or ()))
    if save:json.dump(dict(receipt=receipt,G=G,stats=dict(stats),records=records),open(save,'w'))
    print(json.dumps(receipt),flush=True)
    return G,r,c,gates,s

if __name__=='__main__':
    f=sys.argv[1] if len(sys.argv)>1 else '0RE'
    assert f in ('0RA','1RA','0RE','0RB','1LB','1LA')
    drive(f,int(sys.argv[2]) if len(sys.argv)>2 else 100000,int(sys.argv[3]) if len(sys.argv)>3 else 1000000,int(sys.argv[4]) if len(sys.argv)>4 else 1000,sys.argv[5] if len(sys.argv)>5 else None)
