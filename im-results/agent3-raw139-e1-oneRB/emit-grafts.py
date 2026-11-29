#!/usr/bin/env python3
"""Refine only old OPEN leaves; preserve original checker and exact replay order.

The grafts are candidate syntax, not a proof. Each generated subtree is
checked at the original primitive semantics by the existing emit.py.
"""
import json, pathlib, sys
BASE=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent/"agent3-raw139-e1-zeroRD"))
import emit
ORDER=emit.ORDER
def main():
    part, bank, out = map(pathlib.Path,sys.argv[1:4])
    code, cap, expected_bound = map(int,sys.argv[4:7])
    p,d=json.loads(part.read_text()),json.loads(bank.read_text())
    assert d["parent"] == [7,24,11,24,14,code,24,16,24,7,24,24]
    assert p["counts"] == d["counts"] and p["open"] == d["open"]
    recipes=d["recipes"]; patches=d["patches"]
    assert set(recipes).isdisjoint(patches)
    assert set(recipes)|set(patches) == {str(i) for i in range(len(p["open"]))}
    idx={tuple(t):str(i) for i,t in enumerate(p["open"])}
    assert len(idx)==len(p["open"])
    opens=[];new_recipes={};counts={"cycle":0,"last":0,"split":0,"far":0,"open":0,"maxquery":0}
    def add(t,rec):
        i=len(opens);opens.append(t.copy());new_recipes[str(i)]=rec
        counts["open"]+=1
        return ["open",t.copy()]
    def patch(n,t):
        k,*a=n
        if k=="block":return add(t,["block",a[0]])
        if k=="split":
            steps,s,kids=a;assert t[s]==24 and len(kids)==24
            counts["split"]+=1;counts["maxquery"]=max(counts["maxquery"],steps)
            outkids=[]
            for v,ch in zip(ORDER,kids):
                tt=t.copy();tt[s]=v;outkids.append(patch(ch,tt))
            return ["split",steps,s,outkids]
        if k in ("cycle","last"):
            counts[k]+=1
            if k=="last":
                assert t.count(24)==1 and t[a[1]]==24
                counts["maxquery"]=max(counts["maxquery"],a[0])
            return n
        raise ValueError(("unresolved graft",t,n))
    def tree(n,t):
        k,*a=n
        if k=="split":
            steps,s,kids=a;assert t[s]==24 and len(kids)==24
            counts["split"]+=1;counts["maxquery"]=max(counts["maxquery"],steps)
            outkids=[]
            for v,ch in zip(ORDER,kids):
                tt=t.copy();tt[s]=v;outkids.append(tree(ch,tt))
            return ["split",steps,s,outkids]
        if k=="open":
            assert a[0]==t
            i=idx[tuple(t)]
            return add(t,recipes[i]) if i in recipes else patch(patches[i],t)
        counts[k]+=1
        if k=="last":counts["maxquery"]=max(counts["maxquery"],a[0])
        return n
    t=tree(p["tree"],d["parent"])
    assert len({tuple(t) for t in opens})==len(opens)
    assert sum(counts[k] for k in ("cycle","last","far","open"))==1+23*counts["split"]
    bound=max([counts["maxquery"]]+[r[1][0] for r in new_recipes.values() if r[0]=="last"])+6
    assert bound==expected_bound,(bound,expected_bound)
    root=part.with_name("grafted.json");rp=part.with_name("grafted-recipes.json")
    root.write_text(json.dumps({"tree":t,"open":opens,"counts":counts},separators=(",",":")))
    rp.write_text(json.dumps(new_recipes,separators=(",",":")))
    emit.PARENT=d["parent"];emit.NS=f"BB6.Agent3Raw139E1OneRBC1Code{code:02d}";emit.PREFIX=f"A3E1OneRBC1Code{code:02d}"
    emit.main(root,rp,out,cap)
if __name__=="__main__":main()
