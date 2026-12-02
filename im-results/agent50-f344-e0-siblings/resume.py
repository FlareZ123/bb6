#!/usr/bin/env python3
"""Resume pinned six-hole discovery from its immutable data artifact."""
import hashlib,json,pathlib,subprocess,sys,shutil
here=pathlib.Path(__file__).resolve().parent
data,out,tools=map(lambda p:pathlib.Path(p).resolve(),sys.argv[1:4]);move=sys.argv[4]
cfg=data/(move+".json");config=json.loads(cfg.read_text())
assert config["move"]==move
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
for f,h in config["sha256"].items():assert sha(data/f)==h,f
for f,h in config["tool_sha256"].items():assert sha(tools/f)==h,f
misses=json.loads((data/"unresolved.json").read_text())
hits=data/"pair"
subprocess.run(["node",str(here/"pair_search.js"),str(data/"unresolved.json"),str(hits)],check=True)
solved=json.loads((hits/"summary.json").read_text());out.mkdir(parents=True,exist_ok=True)
for i,v in solved.items():
    assert misses[i]==v["table"]
    name=config["prefix"]+"Pair"+i
    subprocess.run([sys.executable,str(here/"emit_pair.py"),str(hits/(i+".json")),str(out),name],check=True)
    config["direct"][i]=[name,"BB6.Agent32AsymNGram."+name+".never",v["table"]]
remaining={i:t for i,t in misses.items() if i not in solved}
(data/"remaining_pair.json").write_text(json.dumps(remaining,indent=2)+"\n")
print("REMAINING",move,len(remaining),remaining,flush=True)
if remaining:raise SystemExit("unresolved rows preserved; no full parent claim")
# Avoid importing every generated direct leaf into every shard; direct modules
# are included by the existing emitter, each individual witness checked by Lean.
cfg.write_text(json.dumps(config,indent=2)+"\n")
shutil.copyfile(here.parent/"agent50-f344-f1-onele"/"F1OneLEBase.lean",out/"F1OneLEBase.lean")
subprocess.run([sys.executable,str(here.parent/"agent34-f344-f1rd"/"emit_late.py"),str(out),str(data),str(tools),str(cfg)],check=True)
