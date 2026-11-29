"""Exact finite closure for F368's bounded pending runs; no depth cutoff."""
from batched import rule
from collections import deque
from hashlib import sha256
from itertools import groupby
import json


def next_s(s,p):
    a=rule(s,p)
    return a[0] if a is not None else None


def closure(K):
    todo=deque(['']);parent={'':None};edges=0;all_states=set()
    while todo:
        s=todo.popleft();v=s
        for r in range(K+1):
            all_states.add((v,r))
            u=next_s(v,0);edges+=1
            if u is None:
                path='1'*r+'0';a=s
                while parent[a] is not None:
                    a,n=parent[a];path='1'*n+'0'+path
                return None,all_states,path,v,edges
            if u not in parent:parent[u]=(s,r);todo.append(u)
            if r<K:
                v=next_s(v,1);edges+=1
                if v is None:
                    path='1'*(r+1);a=s
                    while parent[a] is not None:
                        a,n=parent[a];path='1'*n+'0'+path
                    return None,all_states,path,None,edges
    return set(parent),all_states,None,None,edges


def main():
    S,Q,path,bad,edges=closure(302)
    assert S is not None and '' in S
    assert (len(S),len(Q),edges)==(457,114949,276485)
    assert max(len(s) for s,r in Q)==579
    assert max(s.count('B')+s.count('C')+2*s.count('b') for s,r in Q)==6
    digest=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest()
    assert digest=='05e879763d27e9dcca7d2d337830da6b18b28938cceeab2743b562376a976cc5'
    print('CLOSED 302',len(S),len(Q),edges,digest)
    S,Q,path,bad,edges=closure(303)
    assert S is None and path is not None
    runs=[(k,len(list(g))) for k,g in groupby(path)]
    assert runs==[('1',3),('0',1),('1',222),('0',1),('1',303),('0',1)]
    assert bad is not None and bad[0]=='B' and ''.join(c for c in bad if c not in 'UV')=='BCC'
    print('FATAL 303',len(path),runs)
    print('fatal suffix',bad)


if __name__=='__main__':main()
