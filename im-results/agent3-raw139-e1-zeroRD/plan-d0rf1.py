#!/usr/bin/env python3
"""Shard the saved exact D0=1RF finite replay into independently checkable regions."""
import argparse,json,hashlib
from pathlib import Path
ORDER=[4*q+2*w+r for w in range(2) for r in range(2) for q in range(6)]
PARENT=[7,24,11,24,14,24,23,16,24,13,24,24]
def plan(part,census,sha):
    assert census["parent"]==PARENT and census["limit"]==140 and census["maxd"]==2
    assert part["counts"]==census["counts"] and part["open"]==census["open"]
    assert len(census["recipes"])==len(part["open"])==2612 and not census["residual"]
    counts={}
    def stats(n):
        if n[0]=="split":
            pairs=[stats(c) for c in n[3]]
            result=(1+sum(p[0] for p in pairs),sum(p[1] for p in pairs))
        else:result=(1,int(n[0]=="open"))
        counts[id(n)]=result
        return result
    total=stats(part["tree"]);regions=[];spine=[]
    def visit(n,t,path):
        nodes,op=counts[id(n)]
        if nodes+120*op<=6500:
            regions.append({"path":path,"table":t,"nodes":nodes,"open":op})
            return
        assert n[0]=="split"
        k,s=n[1:3];assert t[s]==24
        spine.append({"path":path,"table":t,"query_step":k,"query_slot":s})
        for j,(v,c) in enumerate(zip(ORDER,n[3])):visit(c,t[:s]+[v]+t[s+1:],path+[j])
    visit(part["tree"],PARENT,[])
    assert sum(x["nodes"] for x in regions)+len(spine)==total[0]
    assert sum(x["open"] for x in regions)==total[1]
    assert len(regions)==1+23*len(spine)
    return {"parent":PARENT,"counts":part["counts"],"replay_sha256":sha,"ordinary_regions":regions,"spine":spine,"exception_indexes":[]}
def main():
    p=argparse.ArgumentParser()
    p.add_argument("part",type=Path);p.add_argument("census",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args();blob=a.part.read_bytes()
    q=plan(json.loads(blob),json.loads(a.census.read_text()),hashlib.sha256(blob).hexdigest())
    a.out.write_text(json.dumps(q,indent=2)+"\n")
    print(len(q["ordinary_regions"]),"regions,",len(q["spine"]),"spine splits",flush=True)
if __name__=="__main__":main()
