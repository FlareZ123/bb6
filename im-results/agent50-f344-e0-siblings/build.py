#!/usr/bin/env python3
"""Complete six-hole upstream Raw0 E0 cuts, using the existing certified emitters."""
import hashlib,json,pathlib,shutil,subprocess,sys
here=pathlib.Path(__file__).resolve().parent
old=here.parent/"agent34-f344-f1rd"
out,data,tools=(pathlib.Path(p).resolve() for p in sys.argv[1:4])
move=sys.argv[4]
assert move in {"0LF","0RA","0RB","0RC","0RD","0RF","1LA","1LF","1RA","1RB","1RC","1RD","1RE"}
name=("Zero" if move[0]=="0" else "One")+move[1:]
parent="1RB0RC0LA---1LD---1LE---"+move+"---------"
assert len(parent)==36 and parent.count("---")==6
out.mkdir(parents=True,exist_ok=True);data.mkdir(parents=True,exist_ok=True)
def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
pins={"discover":"453f931a83f626d26757c219f626f838e6ed02cd2423009adc6e1983b2d21ac6",
      "ngram":"d178d6e860d6de028efca1bf0223fbd8746747deac72d43156d690c40ed6367b",
      "run42.py":"5e5172d8bbddedf4c8a3f8bfa4e8b82fe2b617ba4ccf57b0a56b4cbe3a732305",
      "emit_packed132.py":"efd1f413c919fb0619264609a0e7674420d6605bfe2a00681d50035ad687fa69"}
for f,sha in pins.items():assert digest(tools/f)==sha,(f,digest(tools/f),sha)
# All six labels admitted. When F has not yet been introduced, there is
# exactly one fresh state, so this is also the correct canonical branching.
subprocess.run([str(tools/"discover"),parent,"6","1000","6","-","-",str(data/move)],check=True)
rows=(data/(move+".open")).read_text().splitlines()
assert len(set(rows))==len(rows)
(data/"unknown.tsv").write_text("".join(f"{i} {t}\n" for i,t in enumerate(rows)))
print("DISCOVERY",move,"open",len(rows),flush=True)
with (data/"unknown.tsv").open() as f,(data/"ngram.tsv").open("w") as g,(data/"misses.tsv").open("w") as h:
    subprocess.run([str(tools/"ngram"),"10"],stdin=f,stdout=g,stderr=h,check=True)
with (data/"misses.tsv").open() as f,(data/"run.tsv").open("w") as g,(data/"runmiss.tsv").open("w") as h:
    subprocess.run([sys.executable,str(tools/"run42.py")],stdin=f,stdout=g,stderr=h,check=True)
def late_query(t):
    p=[t[i:i+3] for i in range(0,36,3)]
    if p.count("---")!=1:return None
    ones=set();q=h=0
    for n in range(14413):
        a=int(h in ones);row=p[2*q+a]
        if row=="---":
            # 5 is the universal maximum finite pre-first-write blank delay.
            return [n,q,a,t] if n+6<=14413 else None
        if row[0]=="1":ones.add(h)
        else:ones.discard(h)
        h+=1 if row[1]=="R" else -1
        q=ord(row[2])-65
    return None
late={};misses={}
for line in (data/"runmiss.tsv").read_text().splitlines():
    i,t=line.split();i=int(i)
    assert rows[i]==t
    l=late_query(t)
    if l is None:misses[str(i)]=t
    else:late[str(i)]=l
(data/"unresolved.json").write_text(json.dumps(misses,indent=2)+"\n")
print("CLASSIFICATION",move,"hard",len(rows),"late",len(late),"unresolved",len(misses),flush=True)
sys.path.insert(0,str(tools));import emit_packed132 as ep
tree=ep.parse(iter((data/(move+".tsv")).read_text().splitlines()),parent)
config={"move":move,"name":name,"prefix":"Raw0E0"+name,"namespace":"BB6.Agent50Raw0E0."+name,
        "parent":parent,"hard":len(rows),"nodes":tree.size,"direct":{},"late":late,"bound":14413,
        "tool_sha256":{f:digest(tools/f) for f in (*pins,"minimize132.py")},
        "sha256":{f:digest(data/f) for f in (move+".tsv","unknown.tsv","ngram.tsv","run.tsv","runmiss.tsv","unresolved.json")}}
cfg=data/(move+".json");cfg.write_text(json.dumps(config,indent=2)+"\n")
if misses:
    raise SystemExit(f"UNRESOLVED {move}: {len(misses)} genuine remaining proof obligations; data preserved")
shutil.copyfile(here.parent/"agent50-f344-f1-onele"/"F1OneLEBase.lean",out/"F1OneLEBase.lean")
subprocess.run([sys.executable,str(old/"emit_late.py"),str(out),str(data),str(tools),str(cfg)],check=True)
print("EXACT ROOT",out/(config["prefix"]+".lean"),flush=True)
