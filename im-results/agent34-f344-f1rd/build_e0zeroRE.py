#!/usr/bin/env python3
"""Complete E0=0RE, E1 sibling cuts; only the three direct counters need bespoke proof."""
import hashlib,json,pathlib,shutil,subprocess,sys
here=pathlib.Path(__file__).resolve().parent
out,data,tools=(pathlib.Path(p).resolve() for p in sys.argv[1:4])
move=sys.argv[4]
name={"1LA":"OneLA","1RA":"OneRA","0RB":"ZeroRB","1RB":"OneRB","0RC":"ZeroRC","1RC":"OneRC","0RD":"ZeroRD","1RD":"OneRD","0LF":"ZeroLF","0RF":"ZeroRF","1LF":"OneLF","1RF":"OneRF"}[move]
# The E0=0RE branch has twelve nontrivial E1 moves (all other E1 moves
# close by direct side cycles).  This script handles every nontrivial child.
parent="1RB0RC0LA---1LD---1LE---0RE"+move+"------"
assert len(parent)==36
out.mkdir(parents=True,exist_ok=True);data.mkdir(parents=True,exist_ok=True)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pins={"discover":"453f931a83f626d26757c219f626f838e6ed02cd2423009adc6e1983b2d21ac6","ngram":"d178d6e860d6de028efca1bf0223fbd8746747deac72d43156d690c40ed6367b","run42.py":"5e5172d8bbddedf4c8a3f8bfa4e8b82fe2b617ba4ccf57b0a56b4cbe3a732305","emit_packed132.py":"efd1f413c919fb0619264609a0e7674420d6605bfe2a00681d50035ad687fa69"}
for f,sha in pins.items():assert digest(tools/f)==sha,(f,digest(tools/f),sha)
subprocess.run([str(tools/"discover"),parent,"6","1000","5","-","-",str(data/move)],check=True)
rows=(data/(move+".open")).read_text().splitlines()
assert len(set(rows))==len(rows)
(data/"unknown.tsv").write_text("".join(f"{i} {t}\n" for i,t in enumerate(rows)))
with (data/"unknown.tsv").open() as f,(data/"ngram.tsv").open("w") as g,(data/"misses.tsv").open("w") as h:
    subprocess.run([str(tools/"ngram"),"10"],stdin=f,stdout=g,stderr=h,check=True)
with (data/"misses.tsv").open() as f,(data/"run.tsv").open("w") as g,(data/"runmiss.tsv").open("w") as h:
    subprocess.run([sys.executable,str(tools/"run42.py")],stdin=f,stdout=g,stderr=h,check=True)
expected={"1RB0RC0LA0RF1LD1LC1LE---0RE1LA0L"+q+"0RF":j for q,j in zip("BCD",(363,367,371))} if move=="1LA" else {}
misses={t:int(i) for i,t in map(str.split,(data/"runmiss.tsv").read_text().splitlines())}
assert set(misses)==set(expected),(move,misses,expected)
direct={str(i):["E0Counter",f"BB6.Agent34E0Counter.M{expected[t]}.never",t] for t,i in misses.items()}
sys.path.insert(0,str(tools))
import emit_packed132 as ep
tree=ep.parse(iter((data/(move+".tsv")).read_text().splitlines()),parent)
config={"move":move,"name":name,"prefix":"E0ZREE1"+name,"namespace":"BB6.Agent34E0ZRE."+name,"parent":parent,"hard":len(rows),"nodes":tree.size,"direct":direct,"bound":7014,"tool_sha256":{f:digest(tools/f) for f in (*pins,"minimize132.py")},"sha256":{f:digest(data/f) for f in (move+".tsv","unknown.tsv","ngram.tsv","run.tsv","runmiss.tsv")}}
config_path=data/(move+".json")
config_path.write_text(json.dumps(config,indent=2)+"\n")
shutil.copyfile(here.parent/"agent50-f344-f1-onele"/"F1OneLEBase.lean",out/"F1OneLEBase.lean")
subprocess.run([sys.executable,str(here/"emit_late.py"),str(out),str(data),str(tools),str(config_path)],check=True)
print(json.dumps(config,indent=2),flush=True)
