#!/usr/bin/env python3
"""Resume exact hard leaves without repeating pair-run discovery."""
from itertools import product
from pathlib import Path
import hashlib,json,subprocess,sys,shutil
here=Path(__file__).resolve().parent
data,out,tools=map(lambda p:Path(p).resolve(),sys.argv[1:4]);move=sys.argv[4]
cfg=data/(move+".json");config=json.loads(cfg.read_text())
assert config["move"]==move
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
for f,h in config["sha256"].items():assert sha(data/f)==h,f
for f,h in config["tool_sha256"].items():assert sha(tools/f)==h,f
MOVES=[w+d+q for q,w,d in product("ABCDEF","01","LR")]
ORDER=[4*q+2*w+r for w,r,q in product(range(2),range(2),range(6))]
def parse(s):
    s=s.replace("_","")
    return [24 if s[i:i+3]=="---" else MOVES.index(s[i:i+3]) for i in range(0,36,3)]
def masks(p,rev,D):
    # Every emitted FAR.Data fixes its start to state 0. fastValid requires
    # push 0 false = 0, hence the flattened transition delta[0] must be 0.
    if len(D) < 2 or len(D) % 2 or D[0] != 0:
        raise AssertionError(("blank-start loop", p, rev, D))
    d=len(D)//2
    N=6*d+1
    h=1<<(N-1)
    T=[0]*(2*N)
    T[N-1]=T[2*N-1]=h
    rules=[]
    for b,l,q in product(range(2),range(d),range(6)):
        a=p[2*q+b]; dst=b*N+6*l+q
        if a==24:
            T[dst]=h;continue
        n,w,r=a//4,(a//2)%2,a%2
        if r!=rev:
            T[dst]=1<<(6*D[2*l+w]+n)
        else:
            for j,x in product(range(d),range(2)):
                if D[2*j+x]==l:
                    rules.append((dst,x*N+6*j+n,w*N))
    while True:
        change=False
        for dst,src,off in rules:
            v=T[src]; new=T[dst]
            while v:
                t=v&-v;v-=t
                new|=T[off+t.bit_length()-1]
            if new!=T[dst]:
                T[dst]=new;change=True
        if not change:break
    z=h
    while True:
        old=z
        for i in range(N):
            if T[i]&z:z|=1<<i
        if old==z:break
    assert z&1==0,(p,rev,D)
    return d,D,T[:N],T[N:],z

out.mkdir(parents=True,exist_ok=True)
remaining=json.loads((data/"remaining_far.json").read_text())
prior_direct=dict(config["direct"])
prior=Path(sys.argv[5]).resolve()
for name,_,_ in prior_direct.values():
    assert (prior/(name+".lean")).exists(),name
moddir=data/"modular"
subprocess.run(["node",str(here/"modular_search.js"),str(data/"remaining_far.json"),str(moddir),move],check=True)
hits=json.loads((moddir/"summary.json").read_text())
for i,v in hits.items():
    assert remaining[i]==v["table"]
    name=config["prefix"]+"Mod"+i
    subprocess.run([sys.executable,str(here/"emit_pair.py"),str(moddir/(i+".json")),str(out),name],check=True)
    config["direct"][i]=[name,"BB6.Agent32AsymNGram."+name+".never",v["table"]]
remaining={i:t for i,t in remaining.items() if i not in hits}
(data/"remaining_modular.json").write_text(json.dumps(remaining,indent=2)+"\n")
print("MOD_TOTAL",move,len(hits),"remaining",len(remaining),remaining,flush=True)
cfg.write_text(json.dumps(config,indent=2)+"\n")
if remaining:
    root=config["prefix"]+"ModLeafBank"
    (out/(root+".lean")).write_text("".join("import "+v[0]+"\n" for v in config["direct"].values())+"\n"+"\n".join("#print axioms "+v[1] for v in config["direct"].values())+"\n")
    (out/"root.txt").write_text(root+"\n")
else:
    shutil.copyfile(here.parent/"agent50-f344-f1-onele"/"F1OneLEBase.lean",out/"F1OneLEBase.lean")
    subprocess.run([sys.executable,str(here.parent/"agent34-f344-f1rd"/"emit_late.py"),str(out),str(data),str(tools),str(cfg)],check=True)
    (out/"root.txt").write_text(config["prefix"]+"\n")
