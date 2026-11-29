import D0ZeroTwo
namespace BB6.Agent14Holdout11
inductive CarryBlock where
  | ordinary (k : Nat)
  | zeroTwo (m j : Nat)

def mixedWord : List CarryBlock → Nat → Nat
  | [], t => t
  | .ordinary k::ks,t => pre (6*k+2) (4*mixedWord ks t)
  | .zeroTwo m j::ks,t => pre (6*m+6) (4*pre (6*j+8) (4*mixedWord ks t))

def mixedCost : List CarryBlock → Nat
  | [] => 0
  | .ordinary k::ks => 34*k+72+mixedCost ks
  | .zeroTwo m j::ks => 34*m+34*j+178+mixedCost ks

def mixedOut : List CarryBlock → Nat → Nat
  | [],x => x
  | .ordinary k::ks,x => push111100 k (16*mixedOut ks x+15)
  | .zeroTwo m j::ks,x => push111100 (m+1) (256*push111100 j (16*mixedOut ks x+15)+60)

theorem mixed_positive (ks : List CarryBlock) (n b : Nat) :
    ∃ a, mixedWord ks (pre (6*n+4) (4*b))=pre 1 a := by
  cases ks with
  | nil => exact ⟨pre (6*n+3) (4*b),by simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩
  | cons h ks =>
    cases h with
    | ordinary k => exact ⟨pre (6*k+1) (4*mixedWord ks (pre (6*n+4) (4*b))),by simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩
    | zeroTwo m j => exact ⟨pre (6*m+5) (4*pre (6*j+8) (4*mixedWord ks (pre (6*n+4) (4*b)))),by simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩

/-- The mixed carry language admits arbitrary numbers of both frame kinds. -/
theorem mixedFrom (ks : List CarryBlock) (k l n b : Nat) :
    nrun (mixedCost ks+34*n+56)
      (d0 (frame k l) (pre 3 (mixedWord ks (pre (6*n+4) (4*b))))) =
      some (d0 (push110 (2*k) l) (pre 7 (4*mixedOut ks (push111100 n (16*b+15))))) := by
  induction ks generalizing k l with
  | nil =>
    simp only [mixedCost,mixedWord,mixedOut,Nat.zero_add,←pre_add]
    rw [show 3+(6*n+4)=6*n+7 by omega,show 34*n+56=(34*n+42)+14 by omega,nrun_add,sweepRestore,Option.bind_some,popFrame]
  | cons h ks ih =>
    let t := mixedWord ks (pre (6*n+4) (4*b))
    obtain ⟨a,ha⟩ : ∃ a,t=pre 1 a := mixed_positive ks n b
    have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
    cases h with
    | ordinary j =>
      simp only [mixedCost,mixedWord,mixedOut,←pre_add]
      rw [show 3+(6*j+2)=6*j+5 by omega]
      change nrun (34*j+72+mixedCost ks+34*n+56) (d0 (frame k l) (pre (6*j+5) (4*t))) = _
      rw [ha,show 34*j+72+mixedCost ks+34*n+56=(14*j+16)+((mixedCost ks+34*n+56)+(56+20*j)) by omega,nrun_add,mergeRun,Option.bind_some,hb,nrun_add]
      have h := ih j (frame k l)
      change nrun (mixedCost ks+34*n+56) (d0 (frame j (frame k l)) (pre 3 t)) = _ at h
      rw [h,Option.bind_some,unwindFrame]
    | zeroTwo m j =>
      simp only [mixedCost,mixedWord,mixedOut,←pre_add]
      rw [show 3+(6*m+6)=6*m+9 by omega]
      change nrun (34*m+34*j+178+mixedCost ks+34*n+56) (d0 (frame k l) (pre (6*m+9) (4*pre (6*j+8) (4*t)))) = _
      rw [show 34*m+34*j+178+mixedCost ks+34*n+56=(14*m+57)+((14*j+23)+((mixedCost ks+34*n+56)+(20*j+20*m+98))) by omega,nrun_add,zeroScan,Option.bind_some,nrun_add,ha,evenMerge,Option.bind_some,hb,nrun_add]
      have h := ih j (push110 1 (4*push110 (2*m+3) (frame k l)+3))
      change nrun (mixedCost ks+34*n+56) (d0 (frame j (push110 1 (4*push110 (2*m+3) (frame k l)+3))) (pre 3 t)) = _ at h
      rw [h,Option.bind_some,←push110_add,specialRestore]

theorem emptyLeftMixed (ks : List CarryBlock) (n b : Nat) :
    nrun (mixedCost ks+34*n+72) (d0 0 (pre 5 (4*mixedWord ks (pre (6*n+4) (4*b))))) =
      some (d0 0 (pre 7 (4*mixedOut ks (push111100 n (16*b+15))))) := by
  let t := mixedWord ks (pre (6*n+4) (4*b))
  obtain ⟨a,ha⟩ : ∃ a,t=pre 1 a := mixed_positive ks n b
  change nrun (mixedCost ks+34*n+72) (d0 0 (pre 5 (4*t))) = _
  rw [ha,show mixedCost ks+34*n+72=16+(mixedCost ks+34*n+56) by omega,nrun_add]
  have h := mergeRun 0 0 a
  simp only [Nat.mul_zero,Nat.zero_add] at h
  rw [h,Option.bind_some]
  have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
  rw [hb]
  have h' := mixedFrom ks 0 0 n b
  simpa [t,push110] using h'

#print axioms emptyLeftMixed
end BB6.Agent14Holdout11
