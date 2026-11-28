from collections import defaultdict
import json,sys,itertools,time,concurrent.futures
from pathlib import Path

def pushfun(n,cap,mod):
    def push(x,b):
        bit,runs=x
        if bit!=b:return (b,(1,)+runs[:n-1])
        j=runs[0]
        if j==0:return x
        jj=j+1 if j<cap+mod-1 else cap
        return (b,(jj,)+runs[1:])
    return push

def check(p,paramsL,paramsR,limit=150000):
    P=[pushfun(*paramsL),pushfun(*paramsR)]
    blank=(0,(0,));tab=[[blank],[blank]];ids=[{blank:0},{blank:0}];D=[{},{}]
    def dfa(d,i,b):
        k=(i,b)
        if k in D[d]:return D[d][k]
        y=P[d](tab[d][i],b);j=ids[d].get(y)
        if j is None:j=len(tab[d]);tab[d].append(y);ids[d][y]=j
        D[d][k]=j;return j
    edges=[defaultdict(set),defaultdict(set)]
    wait=[defaultdict(list),defaultdict(list)]
    for e in edges:e[0].add((0,0))
    seen={(0,0,0,0)};todo=[(0,0,0,0)];failure=False;capped=False
    def add(x):
        nonlocal failure,capped
        if x not in seen:
            seen.add(x);todo.append(x)
            if p[2*x[0]+x[1]] is None:failure=True
            if len(todo)>=limit:capped=True
    def pop(x,edge,pushed):
        q,b,l,r=x;m=p[2*q+b];s=m[2];c,pre=edge
        if m[1]:add((s,c,pushed,pre))
        else:add((s,c,pre,pushed))
    def addEdge(d,x,b,pre):
        if (b,pre) in edges[d][x]:return
        e=(b,pre);edges[d][x].add(e)
        for c,j in wait[d][x]:
            pop(c,e,j)
            if failure or capped:return
    i=0
    while i<len(todo) and not failure and not capped:
        c=todo[i];i+=1;q,b,l,r=c;m=p[2*q+b];w,d,s=m;d=int(not d)
        x=(r if d else l);j=dfa(d,x,w);addEdge(d,j,w,x)
        z=l if d else r;wait[1-d][z].append((c,j))
        for e in edges[1-d][z]:
            pop(c,e,j)
            if failure or capped:break
    return not failure and not capped,len(todo),edges,seen,D,tab

def table(s):
    s=s.replace('_',''); return [None if (x:=s[i:i+3])=='---' else (int(x[0]),x[1]=='R',ord(x[2])-65) for i in range(0,36,3)]

def test(row):
    i,s=row; p=table(s); st=time.time(); tries=0; best=0
    params=sorted(itertools.product(range(1,6),range(1,6),(1,2,3,4,6)),key=lambda x:(x[1]+x[2])**x[0])
    for l,r in itertools.chain(((x,x) for x in params),((x,y) for x in params[:35] for y in params[:35] if x!=y)):
        # Most large configurations are explored only after the compact cases.
        h=check(p,l,r,limit=100000); tries+=1;best=max(best,h[1])
        if h[0]:
            return {'id':i,'table':s,'l':l,'r':r,'states':h[1],'tries':tries,'sec':time.time()-st}
        if time.time()-st>100:break
    return {'id':i,'tries':tries,'max':best,'sec':time.time()-st}
if __name__=='__main__':
    rows=[(x['id'],x['table']) for x in map(json.loads,Path('census.jsonl').read_text().splitlines()) if 'entry' not in x and x['id'] not in (58,66,69,170)]
    with concurrent.futures.ProcessPoolExecutor(max_workers=4) as e:
        for h in e.map(test,rows): print(json.dumps(h),flush=True)
