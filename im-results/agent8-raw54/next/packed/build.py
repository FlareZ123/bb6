from collections import defaultdict, deque
import json,sys,time
TABLE='1RB0RE_1RC0RC_0RD0RF_1LD0LE_1LA1LC_---0RA'
T=[None if x=='---' else (int(x[0]),x[1]=='R',ord(x[2])-65) for s in TABLE.split('_') for x in (s[:3],s[3:])]
class Graph:
    def __init__(self,params):
        self.block,self.depth,self.cap,self.mod=params
        self.nodes=[(0,0,((0,0),))];self.ids={self.nodes[0]:0}
        self.delta={}; self.pred=defaultdict(list);self.wait=defaultdict(set)
        self.pred[0].append((0,0))
    def push(self,i,b,add,side):
        k=(i,b)
        if k in self.delta:return self.delta[k]
        phase,v,runs=self.nodes[i];phase+=1;v=(v<<1)|b
        if phase<self.block:n=(phase,v,runs)
        else:
            a,c=runs[0]
            if v!=a:rs=((v,1),)+runs[:self.depth-1]
            elif c==0:rs=runs
            else:rs=((a,c+1 if c<self.cap+self.mod-1 else self.cap),)+runs[1:]
            n=(0,0,rs)
        j=self.ids.get(n)
        if j is None:j=len(self.nodes);self.ids[n]=j;self.nodes.append(n)
        self.delta[k]=j
        edge=(b,i)
        if edge not in self.pred[j]:
            self.pred[j].append(edge)
            for q,other in self.wait[j]:
                add((q,b, i,other) if side==0 else (q,b,other,i))
        return j
    def pop(self,i,q,other,add,side):
        k=(q,other)
        if k in self.wait[i]:return
        self.wait[i].add(k)
        for b,j in self.pred[i]:add((q,b,j,other) if side==0 else (q,b,other,j))

def main():
    output=sys.argv[1]
    params=tuple(map(int,sys.argv[2].split(','))) if len(sys.argv)>2 else (15,3,1,2)
    L=Graph(params);R=Graph(params);S=set();Q=deque()
    def add(s):
        if s not in S:S.add(s);Q.append(s)
    add((0,0,0,0));t=time.monotonic();k=0
    while Q:
        q,a,l,r=Q.popleft();m=T[2*q+a]
        if m is None:raise RuntimeError(('hole',q,a,l,r,len(S)))
        w,d,n=m
        if d:
            ll=L.push(l,w,add,0);R.pop(r,n,ll,add,1)
        else:
            rr=R.push(r,w,add,1);L.pop(l,n,rr,add,0)
        k+=1
        if k%100000==0:print(k,len(S),len(L.nodes),len(R.nodes),time.monotonic()-t,flush=True)
        if len(S)>500000:raise RuntimeError('limit')
    print('closed',len(S),len(L.nodes),len(R.nodes),len(L.delta),len(R.delta),time.monotonic()-t,flush=True)
    assert (0,0,0,0) in S and (0,0) in L.pred[0] and (0,0) in R.pred[0]
    for q,a,l,r in S:
        w,d,n=T[2*q+a]
        if d:
            ll=L.delta[l,w];assert (w,l) in L.pred[ll];assert all((n,b,ll,j) in S for b,j in R.pred[r])
        else:
            rr=R.delta[r,w];assert (w,r) in R.pred[rr];assert all((n,b,j,rr) in S for b,j in L.pred[l])
    def ser(g):return dict(n=len(g.nodes),delta=sorted((i,b,j) for (i,b),j in g.delta.items()),pred=sorted((i,sorted(v)) for i,v in g.pred.items() if v))
    with open(output,'w') as f:
        json.dump(dict(table=TABLE,params=params,left=ser(L),right=ser(R),states=sorted(S)),f,separators=(',',':'))
if __name__=='__main__':main()
