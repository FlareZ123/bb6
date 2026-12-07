"""Emit a finite packed-tape witness with kernel-checked arbitrary-tail sweeps.
Each endpoint is an exact sentinel integer encoding, not a trimmed tape.
The Python simulator chooses certificates; Lean verifies every primitive
or sweep segment and unpacks the unique final zipper state.
"""

def long_prefix(r,s,step,word):
    t=r["query"]; z=(0,"","");j=0;elapsed=0
    s+=["set_option linter.unusedSimpArgs false",
        "set_option exponentiation.threshold 10000",
        "open BB6.Agent32PackedQuery",
        "theorem push_pos_iff (b : Bool) (x : Nat) : 0 < push b x ↔ 0<x ∨ b=true := by",
        "  cases b <;> simp [push] <;> omega"]
    fin_simp=",".join(f"(show ({i}:Fin 6).val={i} by rfl)" for i in range(6))
    simp="  simp [prun,pstep,pmove,table,pre,top_push,pop_push,hl,hr,push_pos_iff,"+fin_simp+"] <;> rfl"
    out="[true,false,true]" if r["table"][27:30]=="0RF" else "[false,true,true]"
    s+=["theorem unitL (L R : Nat) (hl : 0<L) (hr : 0<R) :",
        "    prun table 1 ⟨3,pre [] (pre [true] L),pre [] R⟩ =",
        "      some ⟨3,pre [] L,pre [] (pre [true] R)⟩ := by",simp,
        "theorem unitB (L R : Nat) (hl : 0<L) (hr : 0<R) :",
        "    prun table 1 ⟨1,pre [true] L,pre [] (pre [true] R)⟩ =",
        "      some ⟨1,pre [true] (pre [true] L),pre [] R⟩ := by",simp,
        "theorem unitC (L R : Nat) (hl : 0<L) (hr : 0<R) :",
        "    prun table 3 ⟨2,pre [true] L,pre [] (pre [true,true,true] R)⟩ =",
        f"      some ⟨2,pre [true] (pre {out} L),pre [] R⟩ := by",simp,
        "def p0 : PZ := ⟨0,1,1⟩"]
    def enc(w):return int("1"+w[::-1],2)
    def packed(z):
        q,l,r=z
        return f"⟨{q},{enc(l)},{enc(r)}⟩"
    def sweep(z):
        q,l,rr=z
        nl=len(l)-len(l.lstrip("1"))
        nr=len(rr)-len(rr.lstrip("1"))
        if q==3 and nl>=8:
            return nl,f"onesL table 3 unitL {nl} {enc(l[nl:])} {enc(rr)} (by decide) (by decide)"
        if q==1 and nl>=1 and nr>=8:
            return nr,f"onesR table 1 unitB {nr} {enc(l[1:])} {enc(rr[nr:])} (by decide) (by decide)"
        if q==2 and nl>=1 and nr>=9:
            n=nr//3
            typ="tripleR101" if out=="[true,false,true]" else "tripleR011"
            return 3*n,f"{typ} table 2 unitC {n} {enc(l[1:])} {enc(rr[3*n:])} (by decide) (by decide)"
        return None
    while elapsed<t:
        sw=sweep(z)
        if sw is not None:
            k,proof=sw
            assert elapsed+k<=t
            for _ in range(k):z=step(r["table"],z)
        else:
            k=0
            while elapsed+k<t and k<32:
                z=step(r["table"],z);k+=1
                if sweep(z) is not None:break
            proof="by rfl"
        j+=1
        s += [f"def p{j} : PZ := {packed(z)}",
              f"theorem part{j} : prun table {k} p{j-1} = some p{j} := {proof}",
              f"theorem pprefix{j} : prun table {elapsed+k} p0 = some p{j} := "+(f"part{j}" if j==1 else f"pjoin (p:=table) (n:={elapsed}) (k:={k}) (a:=p0) (b:=p{j-1}) (c:=p{j}) pprefix{j-1} part{j}")]
        elapsed+=k
    q,l,rr=z
    s += [f"def c{j} : Z0 := ⟨{q},{word(l)},{word(rr)}⟩",
          f"theorem prefix{j} : run0 table {t} ⟨0,[],[]⟩ = some c{j} := by",
          "  apply unpackage",f"  change prun table {t} p0 = some (pack c{j})",
          f"  rw [show pack c{j} = p{j} by decide +kernel]",f"  exact pprefix{j}"]
    return j,z
