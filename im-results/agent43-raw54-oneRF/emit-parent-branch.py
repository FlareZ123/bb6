#!/usr/bin/env python3
"""Generate one exact F0 branch using Agent8's already checked envelope machinery.
No new trusted checker: every discovery certificate is consumed at its frozen table."""
import argparse,json,os,sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
sys.path.insert(0,str(REPO/"im-results/agent8-raw54"))
import Raw54ChoiceBranchGen as generator
from Raw54OneRDFARBankGen import codes
from cycle_banks import emit as emit_cycle
from cycle_chunks import generate as emit_cycle_a

B=100000
NS="BB6.Agent43.Raw54RootOneRF"
ROOT="1RB---1RC---0RD---1LD0LE---1RF------"
MOVES=[f"{w}{d}{q}" for w in range(2) for d in "LR" for q in "ABCDEF"]
def far_codes(t):
    return [24 if x=="---" else 4*(ord(x[2])-65)+2*int(x[0])+int(x[1]=="R")
            for x in (t[i:i+3] for i in range(0,36,3))]

def residuals(tree):
    if tree[0]=="open":
        yield tree[1]
    elif tree[0]=="split":
        for q in range(6):
            for w in range(2):
                for d in range(2):
                    yield from residuals(tree[3][12*w+6*d+q])

def emit_leaf(out,i,t,recipe):
    mod=f"Raw54OneRFLeaf{i:03d}"
    ns=f"{NS}.{mod}"
    typ,*a=recipe
    imports=["Raw54OneRDGraft","ZeroLAPrefix"]
    proof=None
    extra=""
    if typ=="never":
        source,source_ns,decl=a
        imports.append(source)
        p=f"{source_ns}.{decl}"
        proof=f"Cover.leaf {p} (fun m hm => weighted_never {B} m ({source_ns}.never m hm))"
    elif typ=="uniform":
        kind,=a
        source="Raw54RootOneRF"+kind
        imports.append(source)
        proof=f"{NS}.{kind}.cover {B}"
    elif typ=="hardtwo":
        for line in (HERE/"hard2.tsv").read_text().splitlines():
            table,cut,ty,n,s,e,k,r,b=line.split()
            if int(ty)==2 and int(e)+int(k)>10000:
                emit_cycle("Raw54RootOneRFCycle"+table[-3:],table,int(e),int(k),int(r),int(b))
        source="Raw54RootOneRFHardTwo"
        imports.append(source)
        proof=f"{NS}.{source}.cover"
    elif typ=="exception-cycle" or (typ=="cycle" and a[0]+a[1]>4000):
        e,k,r,b=a
        source="Raw54RootOneRFCycleA" if typ=="exception-cycle" else mod+"Cycle"
        if typ=="exception-cycle":
            emit_cycle_a(source,t,e,k,r,b)
        else:
            emit_cycle(source,t,e,k,r,b)
        imports.append(source)
        src_ns=f"{NS}.{source}"
        proof=f"Cover.leaf {src_ns}.table (fun m hm => weighted_never {B} m ({src_ns}.never m hm))"
    elif typ=="cycle" or typ=="last":
        if typ=="cycle":
            e,k,r,b=a
            term=f".cycle {e} {k} {str(bool(r)).lower()} ({b})"
        else:
            n,s=a
            term=f".last {n} ({s//2},{str(bool(s%2)).lower()})"
        extra=f"""def tree : Cut := .closed ({term})
theorem checked : check {B} p 6 tree = true := (prefixCheck_eq _ _ _ _).symm.trans (by decide)
theorem cover : Cover (WeightedBound {B}) p := Cover.leaf p (fun m hm =>
    complete {B} p tree (by decide) (codes_nohalt _) checked (by decide) m hm)
"""
    else:
        raise ValueError(recipe)
    if proof is not None:
        # Both the target literal and the source certificate are explicitly
        # typed; a swapped label, reflection or changed hole cannot pass.
        extra=f"""theorem cover : Cover (WeightedBound {B}) p :=
  transportCover (Nat.le_refl {B}) (by decide) ({proof})
"""
    src="".join("import "+x+"\n" for x in dict.fromkeys(imports))
    src+=f"""set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent43.Raw54ZeroLA BB6.Agent8Raw54.OneRDGraft
def p : PartialMachine := FAR.fromCodes {far_codes(t)}
{extra}
#print axioms cover
end {ns}
"""
    (out/(mod+".lean")).write_text(src)
    return mod

def emit_ledger(out,idx,tree,ledger):
    ids={t:i for i,t in enumerate(sorted(ledger))}
    tables=list(dict.fromkeys(residuals(tree)))
    names=[]
    for t in tables:
        names.append(emit_leaf(out,ids[t],t,ledger[t]))
    module=f"Raw54OneRFResidualLedger{idx:02d}"
    ns=f"{NS}.Ledger{idx:02d}"
    text="import Raw54OneRDGraft\n"+"".join("import "+m+"\n" for m in names)
    text+=f"""set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8Raw54.OneRDGraft
def keys : List (List (Option Transition)) := [{",".join(f"key {NS}.{m}.p" for m in names)}]
theorem covered : CoveredKeys {B} keys :=
  {"".join(f"consCovered {NS}.{m}.cover (" for m in names)}emptyCovered {B}{")"*len(names)}
#print axioms covered
end {ns}
"""
    (out/(module+".lean")).write_text(text)
    return module,ns,len(names)

def emit_direct_cycle(out,idx,table,tree):
    """Short whole-cylinder side cycles need no generated FAR or ledger."""
    _,entry,period,right,bound=tree
    assert type(right) is bool and period>0 and entry+period<=500
    mod=f"Raw54OneRFChoiceBranch{idx:02d}"
    ns=f"{NS}.ChoiceBranches"
    body=f"""import ZeroLAPrefix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}.{mod}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent43.Raw54ZeroLA
def p : PartialMachine := FAR.fromCodes {far_codes(table)}
def tree : Cut := .closed (.cycle {entry} {period} {str(right).lower()} ({bound}))
theorem checked : check {B} p 6 tree = true :=
  (prefixCheck_eq _ _ _ _).symm.trans (by decide)
theorem cover : Cover (WeightedBound {B}) p := Cover.leaf p (fun m hm =>
  complete {B} p tree (by decide) (codes_nohalt _) checked (by decide) m hm)
#print axioms cover
end {ns}.{mod}
"""
    (out/(mod+".lean")).write_text(body)
    closed=mod+"Closed"
    (out/(closed+".lean")).write_text(f"""import {mod}
namespace {ns}.{closed}
open BB6Coverage BB6.Agent13BlankDelay
theorem cover : Cover (WeightedBound {B}) {ns}.{mod}.p := {ns}.{mod}.cover
#print axioms cover
end {ns}.{closed}
""")
    print(json.dumps({"root":closed+".lean","theorem":f"{ns}.{closed}.cover",
                      "table":table,"residual_leaves":0,"direct_cycle":tree},
                     sort_keys=True),flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("prepared",type=Path);p.add_argument("out",type=Path);p.add_argument("idx",type=int)
    p.add_argument("--max-nodes",type=int,default=1200)
    p.add_argument("--greedy-dim",type=int,default=7)
    a=p.parse_args()
    idx=a.idx; assert 0<=idx<24
    prepared,out=a.prepared.resolve(),a.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    tree_path=prepared/f"branch-{idx:02d}.json"
    obj=json.loads(tree_path.read_text())
    expected=ROOT[:30]+MOVES[idx]+ROOT[33:]
    assert obj["table"]==expected
    if obj["tree"][0]=="cycle":
        emit_direct_cycle(out,idx,expected,obj["tree"])
        return
    ledger=json.loads((prepared/"oneRF-residuals.json").read_text())
    os.chdir(out)
    mod,ns,count=emit_ledger(out,idx,obj["tree"],ledger)
    def load_cut(path,selected):
        assert selected==[idx]
        return obj["tree"],codes(expected)
    generator.load_cut=load_cut
    generator.NS=f"{NS}.ChoiceBranches"
    generator.name=lambda path:"Raw54OneRFChoiceBranch"+"_".join(f"{x:02d}" for x in path)
    generator.emit(tree_path,prepared/"oneRF-bank-specs.txt",[idx],out,a.max_nodes,a.greedy_dim)
    root=out/(generator.name([idx])+"Closed.lean")
    text=root.read_text()
    text=text.replace("import Raw54ResidualLedger","import "+mod)
    text=text.replace("BB6.Agent8Raw54.ResidualLedger",ns)
    text=text.replace("ResidualLedger.keys",ns+".keys").replace("ResidualLedger.covered",ns+".covered")
    root.write_text(text)
    print(json.dumps({"root":root.name,"theorem":f"{generator.NS}.{root.stem}.cover",
                      "table":expected,"residual_leaves":count},sort_keys=True),flush=True)

if __name__=="__main__":
    main()
