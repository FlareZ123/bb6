import H013Transient

namespace H013Separator
open Mode

/-- A C-service layer with a sealed high bit. The high bit is represented by
5,1 at zero and 0,1,1 at one. Both encodings preserve the far suffix. -/
def cSeal (bs : List Bool) (h : Bool) (L : List Nat) : List Nat :=
  bitsL bs ++ (if h then [0,1,1] else [5,1]) ++ L

def cSealVal (bs : List Bool) (h : Bool) : Nat :=
  bval bs + if h then 2^bs.length else 0

def cSealPop (bs : List Bool) (h : Bool) : Nat :=
  pop bs + if h then 1 else 0

theorem cSeal_good (bs : List Bool) (h : Bool) {L : List Nat} (hi : GoodWord L) :
    GoodWord (cSeal bs h L) := by
  cases h
  · simpa [cSeal,List.append_assoc] using good_append (bits_good bs) (good_append (L := [5,1]) (by simp [GoodWord,allowed]) hi)
  · simpa [cSeal,List.append_assoc] using good_append (bits_good bs) (good_append (L := [0,1,1]) (by simp [GoodWord,allowed]) hi)

theorem cSealVal_bound (bs : List Bool) (h : Bool) :
    cSealVal bs h < 2^(bs.length+1) := by
  have H := bval_bound bs
  cases h <;> simp [cSealVal,Nat.pow_succ] <;> omega

/-- The sealed high-bit flip requests no tail calls. -/
theorem cSeal_flip (n : Nat) (L : List Nat) (hi : GoodWord L) :
    OpenRun (5+10*n) ⟨D,cSeal (List.replicate n true) false L,[]⟩
      ⟨C,cSeal (List.replicate n false) true L,[]⟩ := by
  have hc : CtxRun 5 ⟨D,[5,1],[]⟩ [] ⟨C,[0,1,1],[]⟩ :=
    ctxEval_sound (fuel := 30) (by decide +kernel)
  have H : OpenRun 5 ⟨D,5::1::L,[]⟩ ⟨C,0::1::1::L,[]⟩ := by
    simpa [frame] using hc.sound (by simp [Inv,GoodWord,allowed]) (TailRun.nil L) hi
  have G := D_zero_power_C n 5 H (good_append (L := [5,1]) (by simp [GoodWord,allowed]) hi)
  rw [show 5+10*n=10*n+5 by omega]
  simpa [cSeal,bits_ones,bits_zeros] using G

/-- A full sealed-layer wrap requests exactly two C calls. -/
theorem cSeal_wrap (n : Nat) {k L M} (ht : NormIter Reply.c 2 k L M) (hi : GoodWord L) :
    OpenRun (23+10*n+k) ⟨D,cSeal (List.replicate n true) true L,[]⟩
      ⟨C,cSeal (List.replicate n false) false M,[]⟩ := by
  have hc : CtxRun 23 ⟨D,[0,1,1],[]⟩ [Reply.c,Reply.c] ⟨C,[5,1],[]⟩ :=
    ctxEval_sound (fuel := 50) (by decide +kernel)
  have H : OpenRun (23+k) ⟨D,0::1::1::L,[]⟩ ⟨C,5::1::M,[]⟩ := by
    simpa [frame] using hc.sound (by simp [Inv,GoodWord,allowed]) ht.tail hi
  have G := D_zero_power_C n (23+k) H
    (good_append (L := [0,1,1]) (by simp [GoodWord,allowed]) hi)
  rw [show 23+10*n+k=10*n+(23+k) by omega]
  simpa [cSeal,bits_ones,bits_zeros] using G

theorem cSeal_range (r : Nat) (bs : List Bool) (h : Bool) {q v k L M}
    (ht : NormIter Reply.c (2*q) k L M) (hi : GoodWord L)
    (hcount : cSealVal bs h+r=2^(bs.length+1)*q+v) (hv : v<2^(bs.length+1)) :
    ∃ cs g K, cs.length=bs.length ∧ cSealVal cs g=v ∧
      K+10*cSealPop cs g+2*q=15*r+10*cSealPop bs h+k ∧
      NormIter Reply.c r K (cSeal bs h L) (cSeal cs g M) := by
  induction r generalizing bs h q v k L M with
  | zero =>
    have hb := cSealVal_bound bs h
    have hq : q=0 := by
      by_cases hn : q=0
      · exact hn
      have H := Nat.mul_le_mul_left (2^(bs.length+1)) (show 1≤q by omega)
      simp only [Nat.mul_one] at H
      omega
    subst q
    change NormIter Reply.c 0 k L M at ht
    cases ht
    exact ⟨bs,h,0,rfl,by omega,by omega,.nil _⟩
  | succ r ih =>
    by_cases hfit : bval bs+1<2^bs.length
    · obtain ⟨a,ds,ha⟩ := bump_exists hfit
      obtain ⟨hl,hd,hp⟩ := bump_spec ha
      have hnext : cSealVal ds h+r=2^(ds.length+1)*q+v := by
        cases h <;> simp [cSealVal,hl] at hcount ⊢ <;> omega
      obtain ⟨cs,g,K,hc,hcv,hk,hr⟩ := ih ds h ht hi hnext (by simpa [hl] using hv)
      have hs : OpenRun (5+10*a) ⟨D,cSeal bs h L,[]⟩ ⟨C,cSeal ds h L,[]⟩ := by
        cases h
        · simpa [cSeal,List.append_assoc] using bump_open_tail ha (5::1::L) (good_append (L := [5,1]) (by simp [GoodWord,allowed]) hi)
        · simpa [cSeal,List.append_assoc] using bump_open_tail ha (0::1::1::L) (good_append (L := [0,1,1]) (by simp [GoodWord,allowed]) hi)
      refine ⟨cs,g,5+10*a+K,by rw [hc,hl],hcv,?_,.cons hs hr⟩
      cases h <;> simp [cSealPop] at hk ⊢ <;> omega
    · have hmax : bval bs+1=2^bs.length := by have H := bval_bound bs; omega
      have hbs : bs=List.replicate bs.length true := bval_injective_length
        (by simp) (by have H := bval_ones bs.length; omega)
      have hpop : pop bs=bs.length := by
        calc
          pop bs = pop (List.replicate bs.length true) := congrArg pop hbs
          _ = bs.length := pop_ones _
      let zs := List.replicate bs.length false
      have hlz : zs.length=bs.length := by simp [zs]
      have hvz : bval zs=0 := bval_zeros _
      have hpz : pop zs=0 := pop_zeros _
      cases h
      · have hnext : cSealVal zs true+r=2^(zs.length+1)*q+v := by
          simp [cSealVal,hlz,hvz] at hcount ⊢
          omega
        obtain ⟨cs,g,K,hc,hcv,hk,hr⟩ := ih zs true ht hi hnext (by simpa [hlz] using hv)
        have hw : OpenRun (5+10*bs.length) ⟨D,cSeal bs false L,[]⟩
            ⟨C,cSeal zs true L,[]⟩ := by
          have H := cSeal_flip bs.length L hi
          rwa [← hbs] at H
        refine ⟨cs,g,5+10*bs.length+K,by rw [hc,hlz],hcv,?_,.cons hw hr⟩
        simp [cSealPop,hpz,hpop] at hk ⊢
        omega
      · cases q with
        | zero =>
          simp [cSealVal,Nat.pow_succ] at hcount hv
          omega
        | succ q =>
          rw [show 2*(q+1)=2+2*q by omega] at ht
          obtain ⟨k1,k2,X,hkk,hx,hy⟩ := ht.split
          have hnext : cSealVal zs false+r=2^(zs.length+1)*q+v := by
            simp [cSealVal,hlz,hvz,Nat.pow_succ,Nat.mul_succ] at hcount ⊢
            omega
          obtain ⟨cs,g,K,hc,hcv,hk,hr⟩ := ih zs false hy (hx.good_end hi) hnext
            (by simpa [hlz] using hv)
          have hw : OpenRun (23+10*bs.length+k1) ⟨D,cSeal bs true L,[]⟩
              ⟨C,cSeal zs false X,[]⟩ := by
            have H := cSeal_wrap bs.length hx hi
            rwa [← hbs] at H
          refine ⟨cs,g,23+10*bs.length+k1+K,by rw [hc,hlz],hcv,?_,.cons hw hr⟩
          simp [cSealPop,hpz,hpop] at hk ⊢
          omega

#print axioms cSeal_range

end H013Separator
