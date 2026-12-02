#!/usr/bin/env python3
"""Recover the missing LA11LF bank using the same frozen partition and checked witness families.

Only certificate discovery is performed here. generate_siblings.py subsequently
replays every candidate against the exact receiving tree and Lean checks it.
"""
from collections import Counter
from pathlib import Path
import base64, gzip, hashlib, json, subprocess, tempfile

ROOT = Path(__file__).resolve().parent
IM = ROOT.parent
PARENT = "1RB---_1RC1LF_0RD---_1LD0RE_---1LA_------"
HARD = "1RB0LE_1RC1LF_0RD0RC_1LD0RE_0LB1LA_---0LA"
OUT = ROOT / "la11lf_candidate.json"

def read(p):
    raw = p.read_bytes()
    if p.name.endswith(".b64"):
        raw = gzip.decompress(base64.b64decode(raw))
    elif p.name.endswith(".gz"):
        raw = gzip.decompress(raw)
    return json.loads(raw)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def run(args, inp=None):
    r = subprocess.run(list(map(str,args)), input=inp, text=True,
                       capture_output=True, check=True)
    return r.stdout

def build(source, target):
    subprocess.run(["g++","-std=c++20","-O3",str(source),"-o",str(target)],check=True)

def table(row):
    return row.replace("_","")

def seed_pool():
    seeds = set((ROOT/"far_seeds.txt").read_text().split())
    params = {}
    def add_param(p):
        params[json.dumps(p,sort_keys=True,separators=(",",":"))] = p
    def visit(x):
        if isinstance(x,dict):
            for s in x.get("seeds",[]):
                if isinstance(s,str):
                    seeds.add(s)
            for v in x.get("bidfa",{}).values():
                if isinstance(v,list) and len(v)>=3 and isinstance(v[1],list):
                    add_param(v[1])
            for v in x.values():
                if isinstance(v,dict):
                    visit(v)
        if isinstance(x,list):
            for v in x:
                if isinstance(v,dict):
                    visit(v)
    compact = read(ROOT/"la1_extra_compact.json.gz.b64")
    seeds.update(compact["seeds"])
    for p in compact["params"]:
        add_param(p)
    for name in ("la1_ra_rf.json.gz.b64","la1_subparents.json","siblings.json",
                 "lf_extra.json.gz.b64","lf_more_subparents.json","lf_remaining.json.gz.b64",
                 "zero_rc_subparents.json","rc_candidate.json","la_candidate.json.gz","rb1_candidate.json.gz"):
        visit(read(ROOT/name))
    visit(read(IM/"agent25-raw55"/"ra_candidate.json"))
    visit(read(IM/"agent25-raw55"/"rb_candidate.json"))
    visit(read(IM/"agent25-raw55"/"olf_subparents.json"))
    visit(read(ROOT/"zero_rc_subparents.json"))
    seeds = sorted(s for s in seeds if s.isdigit() and len(s)%2==1 and len(s)<=21 and s[0] in "01")
    return seeds, list(params.values())

def main():
    with tempfile.TemporaryDirectory(prefix="raw55-la11lf-") as tmp:
        w=Path(tmp)
        enum,far,ngram=(w/n for n in ("enum","far","ngram"))
        build(IM/"agent2-tnf-raw124"/"fast_partition.cpp",enum)
        build(IM/"agent19-raw40-cut"/"farbank.cpp",far)
        build(IM/"agent1-ngram"/"ngram.cpp",ngram)
        prefix=w/"base"
        print(run([enum,PARENT,1000,32,prefix]),flush=True)
        op=prefix.with_suffix(".open").read_bytes()
        tr=prefix.with_suffix(".json").read_bytes()
        rows=op.decode().splitlines()
        tree=json.loads(tr)
        assert len(rows)==len(set(rows)) and rows[11]==HARD
        counts=Counter()
        def visit(t):
            counts[t[0]]+=1
            if t[0]=="split":
                for child in t[3]: visit(child)
        visit(tree)
        assert counts["open"]==len(rows)
        spec=dict(move="1LA",b1="1LF",parent=PARENT,bound=55000,
                  root=tree[1:3],counts=dict(counts),openSha=sha(op),treeSha=sha(tr),
                  seeds=[],far=0,recipes=[],counters={},late={},ngrams={},bidfa={},lateCycles={})
        def inp(ids):
            return "".join(f"{i} {table(rows[i])}\n" for i in sorted(ids))
        ids=set(range(len(rows)))-{11}
        seeds,params=seed_pool()
        seedfile=w/"seeds"
        seedfile.write_text("\n".join(seeds)+"\n")
        def far_hits(out):
            return {int(i):code for i,code in (line.split() for line in out.splitlines())}
        # First replay already discovered automata, then search only residuals.
        hits=far_hits(run([far,0,seedfile],inp(ids)))
        missing=ids-set(hits)
        if missing:
            hits.update(far_hits(run([far,5],inp(missing))))
        spec["seeds"]=sorted(set(hits.values()))
        seedfile.write_text("\n".join(spec["seeds"])+"\n")
        # Replay the reduced seed set on the exact full roster. This defines
        # the actual FAR partition used by generate_siblings, not guessed IDs.
        hits=far_hits(run([far,0,seedfile],inp(set(range(len(rows))))))
        assert 11 not in hits, "source-proved leaf unexpectedly covered by FAR"
        spec["far"]=len(hits)
        missing=ids-set(hits)
        print("FAR",len(hits),"remaining",len(missing),flush=True)
        if missing:
            for line in run([ngram,8],inp(missing)).splitlines():
                i,k,c,*_=line.split()
                spec["ngrams"][i]=[table(rows[int(i)]),int(k),int(c)]
            missing-=set(map(int,spec["ngrams"]))
        # A cheap deeper exact replay handles genuine late cycles/last holes
        # before more expensive abstractions. It must leave the outer tree intact.
        for i in sorted(missing):
            if rows[i].count("---")!=1:
                continue
            p=w/f"late-{i}"
            run([enum,rows[i],50000,128,p])
            a=json.loads(p.with_suffix(".json").read_bytes())
            if a[0]=="cycle" and a[1]+a[2]<=7000:
                spec["lateCycles"][str(i)]=[table(rows[i]),*a[1:]]
            elif a[0]=="last":
                spec["late"][str(i)]=[table(rows[i]),a[1],a[2]]
        missing-=set(map(int,spec["late"]))|set(map(int,spec["lateCycles"]))
        if missing:
            req=w/"abstract.json"
            req.write_text(json.dumps({"rows":[[i,table(rows[i])] for i in sorted(missing)],"params":params}))
            js=IM/"agent25-raw43"/"discover_abstract.js"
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
            for line in run(["node","-e",code,js,req]).splitlines():
                i,t,p,sz=json.loads(line)
                spec["bidfa"][str(i)]=[t,p,sz]
            missing-=set(map(int,spec["bidfa"]))
        if missing:
            for line in run([ngram,12],inp(missing)).splitlines():
                i,k,c,*_=line.split()
                spec["ngrams"][i]=[table(rows[int(i)]),int(k),int(c)]
            missing-=set(map(int,spec["ngrams"]))
        OUT.write_text(json.dumps(spec,sort_keys=True,separators=(",",":"))+"\n")
        print("LA11LF counts",dict(counts),"FAR",spec["far"],"ngram",len(spec["ngrams"]),
              "BiDFA",len(spec["bidfa"]),"late",len(spec["late"]),
              "lateCycles",len(spec["lateCycles"]),"source sweep",1,flush=True)
        print("Uncovered",[(i,rows[i]) for i in sorted(missing)],flush=True)
        assert not missing, "incomplete candidate bank; see generated JSON and exact missing rows"

if __name__=="__main__":
    main()
