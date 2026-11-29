"""1RB prefix proof cuts, using the packed checker with a proved soundness bridge."""
import sys,json
from pathlib import Path
D=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(D))
from Raw54OneRDFARBankGen import codes
PARENT="1RB---_1RC---_0RD---_1LD0LE_---1RB_------"
NS="BB6.Agent8Raw54.RBChoiceBranches"
def load_cut(tree_path,path):
    t=json.loads(tree_path.read_text())
    p=codes(PARENT)
    assert t[:3]==["split",8,5]
    for v in path:
        assert t[0]=="split"
        p[t[2]]=v
        t=t[3][v]
    return t,p
def name(path):
    return "Raw54RBChoiceBranch"+"_".join(f"{v:02d}" for v in path)
def main():
    tree,bank,out=map(Path,sys.argv[1:4])
    path=[int(x) for x in sys.argv[4].split(",")]
    limit=int(sys.argv[5]) if len(sys.argv)>5 else 1500
    greedy=int(sys.argv[6]) if len(sys.argv)>6 else 5
    out.mkdir(parents=True,exist_ok=True)
    b=out/"bank-input.txt"
    b.write_text("\n".join(f"⟨{str(w[0]=='1').lower()},{(len(w)-1)//2},by decide,{[int(c,36) for c in w[1:]]}⟩" for w in bank.read_text().split())+"\n")
    source=(D/"Raw54ChoiceBranchGen.py").read_text()
    source=source.replace("Raw54ChoiceAudit","Raw54PackedAudit").replace("BB6.Agent8Raw54.ChoiceAudit","BB6.Agent8Raw54.CoarseAudit")
    source=source.replace("CoarseAudit.prefixCheck","PackedAudit.prefixCheck").replace("CoarseAudit.close","PackedAudit.close")
    ns={"__name__":"rb_branch"}
    exec(compile(source,str(D/"Raw54ChoiceBranchGen.py"),"exec"),ns)
    ns.update(load_cut=load_cut,name=name,NS=NS)
    ns["emit"](tree,b,path,out,limit,greedy)
    (out/(name(path)+"Closed.lean")).unlink()
if __name__=="__main__":main()
