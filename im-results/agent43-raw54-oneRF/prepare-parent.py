#!/usr/bin/env python3
"""Pack the frozen 1RF discovery into the existing sparse-envelope audit format.
Run only after reproduce-discovery.sh; no discovery result is a proof."""
import json
from pathlib import Path

ROOT = "1RB---1RC---0RD---1LD0LE---1RF------"
MOVES = [f"{w}{d}{q}" for w in range(2) for d in "LR" for q in "ABCDEF"]

def read_far():
    certs = {}
    for filename in ["1RF-bank.far", "1RF-mut.far"]:
        for line in Path(filename).read_text().splitlines():
            table, rev, dim, *rest = line.split()
            dim = int(dim)
            raw = tuple(map(int, rest[:2*dim]))
            assert len(rest) == 2*dim + 2*(6*dim+1) + 1
            assert raw[0] == 0 and all(0 <= x < dim for x in raw)
            assert table not in certs
            certs[table] = (int(rev), dim, raw)
    bank = sorted(set(certs.values()))
    indices = {v:i for i,v in enumerate(bank)}
    Path("oneRF-bank-specs.txt").write_text("".join(
        f"⟨{str(bool(rev)).lower()},{d},by decide,{list(raw)}⟩\n"
        for rev,d,raw in bank))
    assert len(certs) == 46766, len(certs)
    return {t:indices[c] for t,c in certs.items()}

def read_residuals():
    ledger = {}
    def add(t, x):
        assert t not in ledger, t
        ledger[t] = x
    for line in Path("1RF-long.tsv").read_text().splitlines():
        t,cut,h,typ,n,s,e,k,d,b=line.split()
        if typ == "2":
            add(t, ["cycle", int(e),int(k),int(d),int(b)])
        elif typ == "1" and h == "1" and int(n)+6 <= 100000:
            add(t, ["last",int(n),int(s)])
    assert len(ledger) == 43, len(ledger)
    for i,t,*_ in json.loads(Path("RootOneRF/specs.json").read_text()):
        mod=f"Raw54ZeroLARootOneRFPeriod{i:03}"
        add(t, ["never",mod,f"BB6.Agent43.{mod}.M{i}","table"])
    for t,kind,args,n,mod,ns in json.loads(Path("RootOneRF/extra.json").read_text()):
        add(t, ["never",mod,ns,"table"])
    for line in Path("remaining-exceptions.tsv").read_text().splitlines():
        t,cut,h,name=line.split()
        name=name.removesuffix("-pending")
        assert t.count("---") == int(h)
        if name == "CycleA":
            add(t, ["exception-cycle",34878,6910,0,22])
        elif name == "HardTwo":
            add(t, ["hardtwo"])
        else:
            add(t, ["uniform",name])
    assert len(ledger) == 294, len(ledger)
    return ledger

def main():
    far,ledger = read_far(),read_residuals()
    seen_far,seen_res = set(),set()
    with Path("1RF.tsv").open() as f:
        def node(expected):
            t,cut,typ,n,s,e,k,d,b=next(f).split()
            assert t == expected and int(cut) == 6
            typ,n,s,e,k,d,b=map(int,(typ,n,s,e,k,d,b))
            holes=t.count("---")
            if typ==0:
                if t in far:
                    seen_far.add(t)
                    return ["far",far[t],holes]
                assert t in ledger,t
                seen_res.add(t)
                return ["open",t]
            if typ==1:
                assert holes==1 and n<=500 and t[3*s:3*s+3]=="---"
                return ["last",n,s]
            if typ==2:
                assert e+k<=500 and k>0
                return ["cycle",e,k,bool(d),b]
            assert typ==4 and holes>1 and n<=500 and t[3*s:3*s+3]=="---",(t,typ)
            kids=[None]*24
            for q in range(6):
                for w in range(2):
                    for direction in range(2):
                        v=12*w+6*direction+q
                        kids[v]=node(t[:3*s]+MOVES[v]+t[3*s+3:])
            return ["split",n,s,kids]
        tree=node(ROOT)
        assert not f.read().strip()
    assert seen_far == set(far) and seen_res == set(ledger)
    assert tree[:3]==["split",7,10],tree[:3]
    # Check the exact receiving path before producing per-branch inputs.
    for v,k in enumerate(tree[3]):
        t=ROOT[:30]+MOVES[v]+ROOT[33:]
        Path(f"branch-{v:02d}.json").write_text(json.dumps({"table":t,"tree":k},separators=(",",":"))+"\n")
    Path("oneRF-residuals.json").write_text(json.dumps(ledger,sort_keys=True,indent=2)+"\n")
    print("FAR",len(seen_far),"residual",len(seen_res),"F0 branches",len(tree[3]),flush=True)

if __name__=="__main__":
    main()
