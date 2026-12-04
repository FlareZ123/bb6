#!/usr/bin/env python3
"""Generate finite rfl proof shards for an arbitrary-tail traveling wave.
The Lean kernel, not this script, validates every ordinary transition.
"""
import pathlib
import sys
out = pathlib.Path(sys.argv[1] if len(sys.argv)>1 else ".")
out.mkdir(parents=True,exist_ok=True)
table=[(1,1,1),(0,1,0),(1,-1,2),(1,1,4),(0,-1,4),(0,-1,3),
       (1,-1,2),(0,-1,0),(0,1,0),(0,-1,5),None,(0,-1,1)]
def step(s):
    q,l,r=s
    bit=l[0] if l else "0"
    assert bit in "01",("read left opaque tail",s)
    tr=table[2*q+int(bit)]
    assert tr is not None,("undefined instruction",s)
    w,d,q=tr
    if d==1:
        bit=r[0] if r else "0"
        assert bit in "01",("read right opaque tail",s)
        return q,bit+str(w)+l[1:],r[1:]
    return q,l[1:],str(w)+r
def trace(s,n):
    a=[s]
    for _ in range(n):
        s=step(s)
        a.append(s)
    return a
def word(s):
    assert set(s)<={"0","1"}
    return "["+",".join("true" if x=="1" else "false" for x in s)+"]"
def cfg(s,symbolic=False):
    q,l,r=s
    if symbolic:
        assert "x" not in l and r.endswith("x") and r.count("x")==1
        return f"⟨{q},{word(l)},{word(r[:-1])}++T⟩"
    return f"⟨{q},{word(l)},{word(r)}⟩"
def write(name,lines):
    (out/(name+".lean")).write_text("\n".join(lines)+"\n")
seed=trace((0,"",""),108818)
assert seed[-1][0:2]==(2,"")
r=seed[-1][2]
P=r[:299]; S=r[299:]
loop=trace((2,"",P+"x"),15902)
assert loop[-1][0:2]==(2,"")
assert loop[-1][2].startswith(P) and loop[-1][2].endswith("x")
X=loop[-1][2][len(P):-1]
assert len(X)==92 and len(S)==464
header=["namespace BB6.Agent48F0Wave","open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent48F0BlankRight",
        "set_option maxRecDepth 100000","set_option maxHeartbeats 0"]
b=["import F0BlankRight"]+header+[f"def Pfx : List Bool := {word(P)}",
     f"def Extra : List Bool := {word(X)}",f"def Tail : List Bool := {word(S)}",
     "def family (n : Nat) : Z0 := ⟨2,[],Pfx++rep Extra n++Tail⟩"]
groups=[]
for name,states,symbolic in [("Seed",seed,False),("Loop",loop,True)]:
    bounds=list(range(0,len(states)-1,8000))+[len(states)-1]
    names=[]
    for i,t in enumerate(bounds):
        if name=="Seed" and t==len(states)-1:
            val="family 0"
        elif name=="Loop" and t==0:
            val="⟨2,[],Pfx++T⟩"
        elif name=="Loop" and t==len(states)-1:
            val="⟨2,[],Pfx++Extra++T⟩"
        else:
            val=cfg(states[t],symbolic)
        arg=" (T : List Bool)" if symbolic else ""
        b.append(f"def {name}Boundary{i}{arg} : Z0 := {val}")
    for i,(start,end) in enumerate(zip(bounds,bounds[1:])):
        mod=f"F0Wave{name}{i:02d}"
        names.append(mod)
        lines=["import F0WaveBase"]+header
        times=list(range(start,end,500))+[end]
        arg=" (T : List Bool)" if symbolic else ""
        def call(n):return f"({n} T)" if symbolic else n
        first=call(f"{name}Boundary{i}")
        prev=first
        seq=None
        for j,(a,z) in enumerate(zip(times,times[1:])):
            if z==end:
                dest=call(f"{name}Boundary{i+1}")
            else:
                d=f"{name}{i:02d}Cfg{j}"
                lines.append(f"def {d}{arg} : Z0 := {cfg(states[z],symbolic)}")
                dest=call(d)
            lemma=f"{name}{i:02d}Step{j}"
            lines.append(f"theorem {lemma}{arg} : run0 table {z-a} {prev} = some {dest} := by rfl")
            if j==0:
                seq=call(lemma)
            else:
                join=f"{name}{i:02d}Join{j}"
                lines.append(f"theorem {join}{arg} : run0 table {z-start} {first} = some {dest} :=")
                lines.append(f"  @join0 table {a-start} {z-a} {first} {prev} {dest} {seq} {call(lemma)}")
                seq=call(join)
            prev=dest
        lines.append(f"theorem {name}Part{i}{arg} : run0 table {end-start} {first} = some {prev} := {seq}")
        lines.append("end BB6.Agent48F0Wave")
        write(mod,lines)
    groups.append((name,names))
b.append("end BB6.Agent48F0Wave")
write("F0WaveBase",b)
final=["import "+m for _,ns in groups for m in ns]+header
for name,names in groups:
    symbolic=name=="Loop"
    def call(n):return f"({n} T)" if symbolic else n
    seq=call(name+"Part0")
    total=15902 if symbolic else 108818
    arg=" (T : List Bool)" if symbolic else ""
    first=call(name+"Boundary0")
    for i in range(1,len(names)):
        start=i*8000
        end=min(total,(i+1)*8000)
        prev=call(name+"Boundary"+str(i))
        dest=call(name+"Boundary"+str(i+1))
        join=name+"Global"+str(i)
        final.append(f"theorem {join}{arg} : run0 table {end} {first} = some {dest} :=")
        final.append(f"  @join0 table {start} {end-start} {first} {prev} {dest} {seq} {call(name+'Part'+str(i))}")
        seq=call(join)
    if symbolic:
        final.append("theorem loop (T : List Bool) : run0 table 15902 ⟨2,[],Pfx++T⟩ = some ⟨2,[],Pfx++Extra++T⟩ := "+seq)
    else:
        final.append("theorem seed : run0 table 108818 ⟨0,[],[]⟩ = some (family 0) := "+seq)
final += ["""theorem growth (n : Nat) :
    run0 table 15902 (family n) = some (family (n+1)) := by
  simpa only [family,rep,List.append_assoc] using loop (rep Extra n++Tail)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 108818 (fun _ => 15902) seed (by intro; decide) growth m hm
#print axioms seed
#print axioms loop
#print axioms growth
#print axioms never
end BB6.Agent48F0Wave"""]
write("F0Wave",final)
print(f"seed 108818; period 15902; shift 92; prefix {len(P)}; seed tail {len(S)}; independent shards {sum(len(ns) for _,ns in groups)}")
