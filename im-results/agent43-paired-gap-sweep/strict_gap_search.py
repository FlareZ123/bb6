#!/usr/bin/env python3
"""Exploratory strict positive prepared-section search, not blank reachability.
Use --variant RD --mode survey --samples 12000 for the short-gap output
survey. Use --mode exhaustive --wall 600 for bounded survival trials.
Requires segment_orbit.py in the same directory.
"""
import argparse,itertools,random,time
import segment_orbit as seg

def packgap(gs,t=0):
    return seg.SW((((((0,1),(0,1))+tuple((g,1) for g in gs)),1),),t)

def survey(v,N):
    r=random.Random(900+v);hist={};examples={};limits=0
    for i in range(N):
        gs=[r.randint(3,20) for _ in range(r.randint(1,12))]
        w=packgap(gs);be,*_=seg.make_seg_engine(v,call_cap=40000,seg_cap=500)
        try:
            for j in range(3):
                w,t=seg.one_section(v,be,w)
                if w.N>3000:limits+=1;break
                ms=w.markers(3000)
                if len(ms)>=2 and ms[0]==ms[1]==(0,1):
                    for k,(g,b) in enumerate(ms[2:],2):
                        if g<=2:
                            key=(g,b,ms[k+1] if k+1<len(ms) else ('tail',min(w.t,10)),k==2)
                            hist[key]=hist.get(key,0)+1
                            examples.setdefault(key,(gs,j,ms[:12],w.t))
        except (OverflowError,TimeoutError,RecursionError,ValueError) as e:
            limits+=1
            if 'halt' in str(e):
                print("HALT",v,gs,j,str(e)[:100],flush=True);break
    print("counts",hist,"examples",examples,"limits",limits,flush=True)

def exhaustive(v,wall):
    r=random.Random(135+v);st=time.monotonic();n=0;counts={}
    def trial(gs):
        w=packgap(gs);be,*_=seg.make_seg_engine(v,call_cap=40000,seg_cap=500)
        steps=0;log=[]
        for i in range(10):
            log.append((w,steps))
            try:
                if seg.double_ok_s(w) and w.t:w,delta=seg.epoch_s(w)
                else:w,delta=seg.one_section(v,be,w)
            except (OverflowError,TimeoutError,RecursionError):
                return 'limit'
            except ValueError as e:
                if 'halt' in str(e):
                    print('HALT',gs,i,steps,str(e)[:200],flush=True)
                    for w,t in log:print('section',t,w.len(),w.blocks[:15],w.t,flush=True)
                    return 'halt'
                return 'other'
            steps+=delta
            if w.N>10**50:return 'limit'
        return 'survive'
    for k in range(2,7):
        G=list(itertools.product(range(3,8),repeat=k));r.shuffle(G)
        for gs in G:
            ans=trial(gs);n+=1;counts[ans]=counts.get(ans,0)+1
            if n%100==0:print(n,counts,round(time.monotonic()-st,2),flush=True)
            if ans=='halt' or time.monotonic()-st>wall:
                print("FINAL",n,counts,flush=True);return
    while time.monotonic()-st<wall:
        k=r.randint(3,14);gs=tuple(r.randint(3,30) for _ in range(k))
        ans=trial(gs);n+=1;counts[ans]=counts.get(ans,0)+1
        if n%100==0:print(n,counts,round(time.monotonic()-st,2),flush=True)
        if ans=='halt':break
    print("FINAL",n,counts,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--variant',choices=['RA','LB','RD'],default='RD')
    p.add_argument('--mode',choices=['survey','exhaustive'],default='survey')
    p.add_argument('--samples',type=int,default=12000)
    p.add_argument('--wall',type=int,default=600)
    a=p.parse_args();v=['RA','LB','RD'].index(a.variant)
    if a.mode=='survey':survey(v,a.samples)
    else:exhaustive(v,a.wall)
