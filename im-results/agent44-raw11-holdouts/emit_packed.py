"""Emit split-row Lean checks for an explicit two-sided stack invariant."""
import json
import sys
from pathlib import Path

def emit(c, module, out, chunk=64):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    ns="BB6."+module
    header="set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option Elab.async false\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent13BitPacked\nnamespace "+ns+"\n"
    def write(name,imports,lines):
        (out/(name+".lean")).write_text("".join("import "+m+"\n" for m in imports)+header+"\n".join(lines)+"\nend "+ns+"\n")
    def stack(s):
        n=len(s["push"]);w=(2*n+1).bit_length();degree=max(1,max(map(len,s["pop"])))
        inv=sum((1+2*j+b)<<(w*(degree*i+k)) for i,x in enumerate(s["pop"]) for k,(b,j) in enumerate(x))
        pd=sum(j<<(w*(2*i+b)) for i,x in enumerate(s["push"]) for b,j in enumerate(x))
        return f"⟨{n},{w},{degree},{hex(inv)},{hex(pd)}⟩"
    table=c["table"].replace("_","")
    data=["def table : PartialMachine := fun s => match s.1.val,s.2 with"]
    for i in range(12):
        t=table[i*3:i*3+3]
        if t!="---":data.append(f'  | {i//2},{str(bool(i%2)).lower()} => some (some ⟨{str(t[0]=="1").lower()},{str(t[1]=="R").lower()},{ord(t[2])-65}⟩)')
    data+=["  | _,_ => none","def left : Stack := "+stack(c["left"]),"def right : Stack := "+stack(c["right"])]
    nr=len(c["right"]["push"]);rows=[[] for _ in range(12)]
    for q,a,l,r in c["rows"]:rows[2*q+a].append(r+nr*l)
    chunks=[]
    for i,row in enumerate(rows):
        row=sorted(set(row));ch=[row[j:j+chunk] for j in range(0,len(row),chunk)];chunks.append(ch)
        for j,x in enumerate(ch):data.append(f"def c{i}_{j} : List Nat := "+str(x))
        data.append(f"def chunks{i} : List (List Nat) := ["+",".join(f"c{i}_{j}" for j in range(len(ch)))+"]")
        data.append(f"def row{i} : Row := ⟨chunks{i},{hex(sum(1<<j for j in row))}⟩")
    data.append("def cert : Cert := ⟨left,right,#["+",".join(f"row{i}" for i in range(12))+"]⟩")
    write(module+"Data",["BitPackedSplit","WeightedTNFCertificate"],data)
    for i,ch in enumerate(chunks):
        q=i//2;a=str(bool(i%2)).lower()
        lines=[f"theorem valid{i} : (row cert {q} {a}).valid = true := by decide +kernel"]
        for j,x in enumerate(ch):lines.append(f"theorem check{i}_{j} : indicesCheck table cert {q} {a} c{i}_{j} = true := by decide +kernel")
        lines.append(f"theorem members{i} (xs : List Nat) (h : xs ∈ (row cert {q} {a}).chunks) : indicesCheck table cert {q} {a} xs = true := by")
        lines.append(f"  change xs ∈ chunks{i} at h")
        lines.append(f"  simp only [chunks{i},List.mem_cons,List.not_mem_nil,or_false] at h")
        if ch:
            if len(ch)==1:lines.append("  subst xs")
            else:lines.append("  rcases h with "+"|".join("rfl" for _ in ch))
            for j in range(len(ch)):lines.append(f"  · exact check{i}_{j}")
        write(module+f"Row{i}",[module+"Data"],lines)
    top=["theorem validAll (q : Fin 6) (a : Bool) : (row cert q a).valid = true := by","  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega","  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl","  all_goals cases a"]+[f"  · exact valid{i}" for i in range(12)]
    top+=["theorem chunksAll (q : Fin 6) (a : Bool) (xs : List Nat) (h : xs ∈ (row cert q a).chunks) : indicesCheck table cert q a xs = true := by","  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega","  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl","  all_goals cases a"]+[f"  · exact members{i} xs h" for i in range(12)]
    top+=["theorem checked : BB6.Agent44BitPackedSplit.SplitCheck table cert := ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,validAll,chunksAll⟩","theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent44BitPackedSplit.never table cert checked m hm","theorem cover (B : Nat) : Cover (WeightedBound B) table := .leaf _ fun m hm => weighted_never B m (never m hm)","#print axioms cover"]
    write(module,[module+f"Row{i}" for i in range(12)],top)

if __name__=="__main__":
    emit(json.load(open(sys.argv[1])),sys.argv[2],sys.argv[3],int(sys.argv[4]) if len(sys.argv)>4 else 64)
