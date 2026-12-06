#!/usr/bin/env python3
"""Independent checker for compressed clipped-token counterexample paths."""
import sys,json

def nexts(K,t):
 m,L,R=t
 clip=lambda x:min(x,K)
 bump=lambda W:(1,clip(W[0]+1),*W[1:]) if W else (1,1)
 good=lambda W:not W or W[0]!=0
 if m=='E':
  if not L:return [('A',(1,),R)]
  a,*W=L;W=tuple(W)
  if a==2:return [('A',bump(W),R)]
  if a!=0 and good(R):return [('E',W,(a,*R))]
  return []
 if not R:return [('E',L,(1,))]
 a,*G=R;G=tuple(G)
 if a==0:return []
 if a==2:return [('E',L,(1,0,*G))]
 if a==3:return [('A',(3,*L),G)] if good(G) else []
 if a>=4:return [('E',L,(1,c,*G)) for c in range(a-2,(a if a==K else a-2)+1)]
 if not G:return [('A',bump(L),())]
 b,*T=G;T=tuple(T)
 if b==0:return [('E',L,(clip(T[0]+3),*T[1:]) if T else ())]
 if b==1:return [('A',(3,*L),T)] if good(T) else []
 if b==2:return [('A',bump(L),(1,*T))]
 if b==3:return [('A',(1,3,*L),T)] if good(T) else []
 return [('A',bump(L),(c,*T)) for c in range(b-1,(b if b==K else b-1)+1)]

def check(K,steps,exceptions):
 t=('A',(),());exception=dict(exceptions)
 assert len(exception)==len(exceptions) and all(0<=i<steps and c>0 for i,c in exceptions)
 for i in range(steps):
  choices=nexts(K,t);c=exception.get(i,0)
  assert c<len(choices),(K,i,c,t)
  t=choices[c]
 assert not nexts(K,t),(K,t)
 assert t[0]=='A' and t[2][:3]==(1,1,0),(K,t)
 print('verified',K,steps,len(exceptions),'dead prefix',t[2][:3])
 return t

if __name__=='__main__':
 for w in json.load(open(sys.argv[1])):check(w['K'],w['steps'],w['exceptions'])
