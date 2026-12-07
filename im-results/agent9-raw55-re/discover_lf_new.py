#!/usr/bin/env python3
"""Discover exact witnesses for a previously unclassified Raw55 canonical child.
This is candidate discovery, not a proof. The receiving Lean generator
must replay all certificates and verify the frozen partition.
"""
import json, sys, tempfile
from pathlib import Path
from collections import Counter
from recover_la11lf import ROOT, IM, build, run, sha, table, seed_pool

tag=sys.argv[1]
if tag in ("LF0LA","LF0LB","LF1LA","LF1LB"):
    parent=f"1RB---_1RC---_0RD---_1LD0RE_---1LF_{tag[2:]}---"
    move="1LF"
    key={"f0":tag[2:]}
elif tag in ("Z0LF","Z1LF"):
    c=tag[1:]
    parent=f"1RB---_1RC---_0RD{c}_1LD0RE_---0RC_------"
    roster=set((IM/"agent25-raw55/Raw55-open.txt").read_text().splitlines())
    previous=json.loads((ROOT/"zero_rc_subparents.json").read_text())
    assert parent in roster and tag not in previous,(tag,parent)
    move="0RC"
    key={"c1":c}
elif tag.startswith("OLF"):
    f=tag[3:]
    parent=f"1RB---_1RC---_0RD---_1LD0RE_---0LF_{f}---"
    roster=set((IM/"agent25-raw55/Raw55-open.txt").read_text().splitlines())
    accepted_or_inflight=json.loads((IM/"agent25-raw55/olf_subparents.json").read_text())
    assert parent in roster and tag not in accepted_or_inflight,(tag,parent)
    move="0LF"
    key={"f0":f}
elif tag.startswith("RE1E"):
    e=tag[4:]
    parent=f"1RB---_1RC---_0RD---_1LD0RE_{e}1RE_------"
    roster=set((IM/"agent25-raw55/Raw55-open.txt").read_text().splitlines())
    assert parent in roster,(tag,parent)
    move="1RE"
    key={"e0":e}
elif tag.startswith("RD0E"):
    e=tag[4:]
    parent=f"1RB---_1RC---_0RD---_1LD0RE_{e}0RD_------"
    roster=set((IM/"agent25-raw55/Raw55-open.txt").read_text().splitlines())
    assert parent in roster,(tag,parent)
    move="0RD"
    key={"e0":e}
elif tag.startswith("X"):
    # Exact remaining five-hole cylinder, not an independently normalized TM.
    # X<e1>_<slot>_<move>, where slots are A0,A1,...,F1 numbered 0..11.
    e, i, mv = tag[1:].split("_")
    i = int(i)
    assert e in ("0LE", "1LE", "1RA", "1RF")
    assert i == {"0LE":8,"1LE":8,"1RA":1,"1RF":11}[e]
    assert len(mv)==3 and mv[0] in "01" and mv[1] in "LR" and mv[2] in "ABCDEF"
    cells = ["1RB","---","1RC","---","0RD","---","1LD","0RE","---",e,"---","---"]
    assert cells[i]=="---"
    cells[i]=mv
    parent="_".join(cells[j]+cells[j+1] for j in range(0,12,2))
    roster=(IM/"agent25-raw55/Raw55-open.txt").read_text().splitlines()
    assert roster.count(parent)==1,(tag,parent)
    move=e
    key={"extra_slot":i,"extra_move":mv}
elif tag.startswith("LB1C"):
    # Exact C1 canonical residuals of E1=1LB, distinct from E1=0LB.
    c=tag[4:]
    parent=f"1RB---_1RC---_0RD{c}_1LD0RE_---1LB_------"
    roster=set((IM/"agent25-raw55/Raw55-open.txt").read_text().splitlines())
    assert parent in roster, (tag,parent)
    move="1LB"
    key={"c1":c}
else:
    raise ValueError(f"unrecognized exact child {tag}")
out=ROOT/(tag.lower()+"_discovery.json")
with tempfile.TemporaryDirectory(prefix="raw55-lf-new-") as tmp:
    w=Path(tmp)
    enum,far,ngram=(w/n for n in ("enum","far","ngram"))
    build(IM/"agent2-tnf-raw124/fast_partition.cpp",enum)
    build(IM/"agent19-raw40-cut/farbank.cpp",far)
    build(IM/"agent1-ngram/ngram.cpp",ngram)
    prefix=w/"tree"
    print(run([enum,parent,1000,32,prefix]),flush=True)
    op=prefix.with_suffix(".open").read_bytes()
    tr=prefix.with_suffix(".json").read_bytes()
    rows=op.decode().splitlines()
    tree=json.loads(tr)
    counts=Counter()
    def visit(t):
        counts[t[0]]+=1
        if t[0]=="split":
            for c in t[3]: visit(c)
    visit(tree)
    assert len(rows)==len(set(rows))==counts["open"]
    spec=dict(move=move,**key,parent=parent,bound=55000,root=tree[1:3],
              counts=dict(counts),openSha=sha(op),treeSha=sha(tr),seeds=[],far=0,
              recipes=[],counters={},late={},ngrams={},bidfa={},lateCycles={})
    ids=set(range(len(rows)))
    def inp(ii): return "".join(f"{i} {table(rows[i])}\n" for i in sorted(ii))
    def checkpoint(missing):
        spec["missing"]=[[i,table(rows[i])] for i in sorted(missing)]
        out.write_text(json.dumps(spec,sort_keys=True,separators=(",",":"))+"\n")
        print(tag,"FAR",spec["far"],"NGRAM",len(spec["ngrams"]),
              "SWEEP",len(spec["recipes"]),"BiDFA",len(spec["bidfa"]),
              "late",len(spec["late"]),"cycle",len(spec["lateCycles"]),
              "missing",len(missing),flush=True)
    seeds,params=seed_pool()
    old=json.loads((ROOT/"lf0le_complete.json").read_text())
    seeds=sorted(set(seeds+old["seeds"]))
    params+= [v[1] for v in old["bidfa"].values()]
    seedfile=w/"seeds"
    seedfile.write_text("\n".join(seeds)+"\n")
    def hits(s): return {int(i):c for i,c in (l.split() for l in s.splitlines())}
    h=hits(run([far,0,seedfile],inp(ids)))
    missing=ids-set(h)
    if missing:
        h.update(hits(run([far,5],inp(missing))))
    spec["seeds"]=sorted(set(h.values()))
    seedfile.write_text("\n".join(spec["seeds"])+"\n")
    h=hits(run([far,0,seedfile],inp(ids)))
    spec["far"]=len(h)
    missing=ids-set(h)
    if missing:
        for line in run([ngram,9],inp(missing)).splitlines():
            i,k,c,*_=line.split()
            spec["ngrams"][i]=[table(rows[int(i)]),int(k),int(c)]
    missing-=set(map(int,spec["ngrams"]))
    checkpoint(missing)
    for i in sorted(missing):
        if rows[i].count("---")!=1: continue
        p=w/f"late-{i}"
        run([enum,rows[i],50000,128,p])
        a=json.loads(p.with_suffix(".json").read_bytes())
        if a[0]=="cycle" and a[1]+a[2]<=7000:
            spec["lateCycles"][str(i)]=[table(rows[i]),*a[1:]]
        elif a[0]=="last" and a[1]<=49000:
            spec["late"][str(i)]=[table(rows[i]),a[1],a[2]]
    missing-=set(map(int,spec["late"]))|set(map(int,spec["lateCycles"]))
    checkpoint(missing)
    # Prefer finite automata before the more costly symbolic search.
    req=w/"abstract.json"
    req.write_text(json.dumps({"rows":[[i,table(rows[i])] for i in sorted(missing)],"params":params}))
    code=r"""
const fs=require('fs'),{solve,search}=new Function(fs.readFileSync(process.argv[1],'utf8'))();
const req=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
for(const [i,t] of req.rows){
  let z=search(t,30000);
  if(z.status!=='ok')for(const p of req.params){
    if(!Array.isArray(p)||p.length!==2)continue;
    z=solve(t,p[0],p[1],30000);
    if(z.status==='ok')break;
  }
  if(z.status==='ok')console.log(JSON.stringify([i,t,z.params,[z.states,z.edges]]));
}
"""
    if missing:
        for line in run(["node","-e",code,IM/"agent25-raw43/discover_abstract.js",req]).splitlines():
            i,t,p,sz=json.loads(line)
            spec["bidfa"][str(i)]=[t,p,sz]
    missing-=set(map(int,spec["bidfa"]))
    checkpoint(missing)
    # Reuse the constructive arbitrary-repeat transfer search and reject
    # anything the receiving recipe emitter cannot translate exactly.
    sys.path.insert(0,str(IM/"agent7-raw49"))
    from emit_sweep_recipes import emit
    req.write_text(json.dumps([[i,table(rows[i])] for i in sorted(missing)]))
    sweep=r"""
const fs=require('fs'),{search}=require(process.argv[1]);
const rows=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
function tape(w){let s=[''];for(const x of w){if(typeof x==='string')s[s.length-1]+=x;else s.push(x.p,'')}return s.join('|')}
for(const [i,t] of rows){
 const z=search([t],12000).found[0];
 if(z)console.log(JSON.stringify([i,t,z.t0,z.C[0],tape(z.C[1]),tape(z.C[2]),z.stages]));
}
"""
    if missing:
        for line in run(["node","-e",sweep,ROOT/"lf0le-sweep-discovery.cjs",req]).splitlines():
            rec=json.loads(line)
            try: emit(rec)
            except (AssertionError,IndexError,ValueError): continue
            spec["recipes"].append(rec)
    missing-={v[0] for v in spec["recipes"]}
    checkpoint(missing)
    print("FINAL UNRESOLVED",json.dumps(spec["missing"]),flush=True)
