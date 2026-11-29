#!/usr/bin/env python3
"""Trade small controller macros for exact literal local windows."""
import argparse,json
from pathlib import Path
from compress_suffix_gap import unpack_input,packed,replay_gap,ones

def main():
 p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('endpoint',type=Path);p.add_argument('plan',type=Path);p.add_argument('output',type=Path);p.add_argument('--min-macro',type=int,default=10000);p.add_argument('--max-gap',type=int,default=250000);p.add_argument('--max-width',type=int,default=512);a=p.parse_args()
 n,origin,q,limit,w=unpack_input(a.input);N,H,Q,K,W=unpack_input(a.endpoint);assert N==n and K==limit
 plan=json.loads(a.plan.read_text());assert plan['limit']==limit
 selected=[r for r in plan['macros'] if r['end']-r['start']>=a.min_macro]
 h=t=0;s={i-origin for i,b in enumerate(w) if b=='1'};start=packed(q,h,s);unique={};summaries=[];gaps=[]
 def direct(end):
  nonlocal q,h,s,t
  while t<end:
   k=min(a.max_gap,end-t);before=packed(q,h,s)
   while True:
    q1,h1,s1,lo,key=replay_gap(q,h,s.copy(),k)
    if len(key[2])<=a.max_width:break
    assert k>1;k//=2
   after=packed(q1,h1,s1);idx=unique.get(key)
   if idx is None:idx=len(summaries);unique[key]=idx;summaries.append(list(key))
   gaps.append(dict(start=t,end=t+k,before=before,after=after,lo=lo,summary=idx));q,h,s,t=q1,h1,s1,t+k
 for r in selected:
  direct(r['start']);assert q==1 and h==r['head']
  m,n0=r['mode'],r['n'];top=h+m;assert s==ones(top,'330'*m+'6'*n0+r['initial'])
  if r['kind']=='full':h+=4;s=ones(h+m,'330'*m+'6'*(n0+1)+r['final'])
  else:q=r['q']//4;h=top-4*r['block']-r['q']%4;s=ones(top,r['controller']+r['final'])
  t=r['end']
 direct(limit);assert t==limit and (q,h,s)==(Q,H-origin,{i-origin for i,b in enumerate(W) if b=='1'})
 out=dict(limit=limit,start=start,finish=packed(q,h,s),macros=selected,gaps=gaps,summaries=summaries,primitive=sum(r['end']-r['start'] for r in gaps))
 a.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
 print(f'macros={len(selected)} gaps={len(gaps)} unique={len(summaries)} primitive={out["primitive"]} distinct_steps={sum(s[-1] for s in summaries)} max_width={max(len(s[2]) for s in summaries)}')
if __name__=='__main__':main()
