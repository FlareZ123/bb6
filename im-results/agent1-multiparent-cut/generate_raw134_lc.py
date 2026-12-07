#!/usr/bin/env python3
"""Generate kernel-checkable Raw134 1LC weighted leaf witnesses."""
import argparse,json,re,subprocess,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
BLOCK=HERE.parent/"agent13-block-far"
sys.path.insert(0,str(BLOCK))
from generate_multi import generate
OPTIONS="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"

def suffix(w): return "" if w==3 else str(w)

def specialize(out,widths):
    ws=sorted(set(widths)-{3})
    if ws:
        subprocess.run([sys.executable,str(BLOCK/"specialize.py"),*map(str,ws)],check=True)
    mirror=(HERE.parent/"agent5-q0-held-blockfar"/"MirrorTransport.lean").read_text()
    for w in ws:
        s=suffix(w)
        (out/f"MirrorTransport{s}.lean").write_text(mirror.replace("import BlockMacro\n",f"import BlockMacro{s}\n").replace("BB6BlockFAR",f"BB6BlockFAR{s}"))
    if 6 in ws:
        s=(HERE.parent/"agent6-raw139-e0-oneLF"/"SparseBlockFAR5.lean").read_text()
        s=s.replace("BlockMacro5","BlockMacro6").replace("BB6BlockFAR5","BB6BlockFAR6").replace("BB6.Agent6SparseBlockFAR5","BB6.Agent1SparseBlockFAR6")
        s=re.sub(r"\b192\b","384",s)
        s=re.sub(r"\b32\b","64",s)
        (out/"SparseBlockFAR6.lean").write_text(s)

def trie(values,default,render):
    def rec(items,depth):
        if not items: return f".leaf ({render(default)})"
        if not depth:
            assert set(items)=={0}
            return f".leaf ({render(items[0])})"
        e,o={},{}
        for i,v in items.items(): (o if i&1 else e)[i//2]=v
        a,b=rec(e,depth-1),rec(o,depth-1)
        return a if a==b and a.startswith(".leaf") else f".fork ({a}) ({b})"
    return rec({i:v for i,v in enumerate(values) if v!=default},max(1,(len(values)-1).bit_length()))

def sparse_large(out,name,data,width=6):
    alphabet=1<<width
    sparse_ns='BB6.Agent1SparseBlockFAR6' if width==6 else 'BB6.Agent6SparseBlockFAR5'
    d,n=data["left_states"]-1,data["right_nodes"]-1
    ns=f"BB6BlockFAR{width}.{name}"
    edges=[[(b,t) for b in range(alphabet) for t in data["edges"][alphabet*v+b]] for v in range(n+1)]
    moves=",".join("none" if m is None else f"some ⟨{str(bool(m[0])).lower()},{str(m[1]).lower()},{m[2]}⟩" for m in data["moves"])
    s=f"import SparseBlockFAR{width}\n{OPTIONS}namespace {ns}\nopen {sparse_ns}\n"
    s+=f"def machine : Table := fun q b => ([{moves}] : List (Option Move))[2*q.val+b.toNat]?.getD none\n"
    def l(xs): return "["+",".join(map(str,xs))+"]"
    def pairs(xs): return "["+",".join(f"({a},{b})" for a,b in xs)+"]"
    for field,vals,default,ty,fmt in [
        ("pushCodes",data["push"],0,"Nat",str),
        ("controlCodes",data["ctrl"],n,"Nat",str),
        ("auxiliaryCodes",data["aux"],n,"Nat",str),
        ("predecessorCodes",data["pred"],[],"List Nat",l),
        ("zeroNextCodes",data["zeroNext"],n,"Nat",str),
        ("edgeCodes",edges,[],"List (Nat × Nat)",pairs)]:
        s+=f"def {field} : VectorTrie ({ty}) := {trie(vals,default,fmt)}\n"
    z=hex(sum(1<<i for i in data["zero_states"]))
    s+=f"""def cert : {sparse_ns}.Data {d} {n} := {{
  start := 0
  pushCodes := pushCodes
  controlCodes := controlCodes
  auxiliaryCodes := auxiliaryCodes
  predecessorCodes := predecessorCodes
  edgeCodes := edgeCodes
  zeroCodes := {z}
  zeroNextCodes := zeroNextCodes
}}
end {ns}
"""
    (out/f"{name}Packed.lean").write_text(s)
    imports=[]; finals=[]
    for kind,dim,f,step in [("zero",n,"cert.zeroCheck",16),("pred",d,"(fun l => symbols.all (cert.predCheckAt l))",2),("rows",d,"(cert.rowsAt machine)",1)]:
        ranges=[(i,min(step,dim+1-i)) for i in range(0,dim+1,step)]
        def join(rs):
            if len(rs)==1:return rs[0][2]
            m=len(rs)//2; left,right=rs[:m],rs[m:]
            return f"(rangeCheck_join {dim} {f} {left[0][0]} {sum(x[1] for x in left)} {sum(x[1] for x in right)} {join(left)} {join(right)})"
        groups=[]
        for j in range(0,len(ranges),16):
            group=ranges[j:j+16]; module=f"{name}{kind.title()}{j//16}"
            imports.append(module)
            s=f"import {name}Packed\n{OPTIONS}namespace {ns}\nopen {sparse_ns}\n"
            pieces=[]
            for i,k in group:
                t=f"{kind}_{i}"
                s+=f"theorem {t} : rangeCheck {dim} {f} {i} {k} = true := by decide +kernel\n"
                pieces.append((i,k,t))
            lo,total=group[0][0],sum(k for _,k in group); t=f"{kind}_group_{j//16}"
            s+=f"theorem {t} : rangeCheck {dim} {f} {lo} {total} = true := {join(pieces)}\nend {ns}\n"
            (out/f"{module}.lean").write_text(s)
            groups.append((lo,total,t))
        finals.append(f"theorem {kind}_full : rangeCheck {dim} {f} 0 {dim+1} = true := {join(groups)}\n")
    s="".join(f"import {m}\n" for m in imports)+OPTIONS+f"namespace {ns}\nopen {sparse_ns}\n"+"".join(finals)
    s+="""theorem base_ok : cert.baseCheck = true := by
  simp only [Data.baseCheck, Bool.and_eq_true]
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, rangeCheck_full _ _ zero_full⟩
theorem pred_ok : cert.predCheck = true := rangeCheck_full _ _ pred_full
theorem rows_ok : cert.rowsCheck machine = true := rangeCheck_full _ _ rows_full
theorem valid : cert.Valid machine := ⟨base_ok,pred_ok,rows_ok⟩
theorem never : ∀ k, ∃ c, run machine k primBlank = some c := cert.sound machine valid
#print axioms never
"""
    (out/f"{name}Proof.lean").write_text(s+f"end {ns}\n")

def consumer(out,t,bound=20000):
    s=suffix(t["width"]);name=t["module"];ns="BB6BlockFAR"+s
    source=f"{ns}.{name}.machine";never=f"{ns}.{name}.never"
    imports=f"import BlockFARBridge{s}\nimport {name}Proof\nimport WeightedTNF\n"; transport=""
    if t["flip"]:
        imports+=f"import MirrorTransport{s}\n"
        transport=(f"def originalMachine : {ns}.Table := {ns}.mirrorTable {source}\n"
                   f"theorem neverOriginal : ∀ n, ∃ c, {ns}.run originalMachine n {ns}.primBlank = some c := by\n"
                   f"  apply {ns}.never_of_mirror originalMachine\n"
                   f"  intro n\n  simpa [originalMachine, {ns}.mirrorTable_involutive] using {never} n\n")
        source,never="originalMachine","neverOriginal"
    (out/f"{name}Consumer.lean").write_text(imports+OPTIONS+f"namespace BB6Generated.{name}\nopen BB6Coverage BB6.Agent13BlankDelay\n"+transport+
        f"def sourceTable : PartialMachine := {ns}.partialTable {source}\n"
        f"theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound {bound} m :=\n  weighted_never {bound} m ({ns}.transfer_never _ m hm {never})\n"
        f"#print axioms safe\nend BB6Generated.{name}\n")

def main():
    p=argparse.ArgumentParser()
    p.add_argument("out",type=Path)
    p.add_argument("--indices",default="0-20")
    a=p.parse_args()
    specs=json.loads((HERE/"raw134_lc_block_specs.json").read_text())
    lim=[int(x) for x in a.indices.split("-")]
    selected=specs[lim[0]:lim[-1]+1]
    assert selected
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    specialize(out,[x["width"] for x in selected])
    for t in selected:
        w=t["width"];name=t["module"]
        print("Generating",name,t["table"],flush=True)
        data=generate(t["table"],out,width=w,runs=t["runs"],cap=t["cap"],mod=t["mod"],flip=t["flip"],name=name,minimize_left=True,left_mode=t["left_mode"],data_only=w==6)
        if w==6:sparse_large(out,name,data)
        consumer(out,t)
    root="".join(f"import {t['module']}Consumer\n" for t in selected)
    root+="".join(f"#print axioms BB6Generated.{t['module']}.safe\n" for t in selected)
    (out/"Raw134LcBank.lean").write_text(root)
if __name__=="__main__":main()
