import D0Mixed
namespace BB6.Agent14Holdout11

/-- All mixed prefixes preserve a leading one when their resolving suffix
    is nonempty and starts with a one. -/
theorem mixedWord_positive (ks : List CarryBlock) (s : Nat)
    (hs : ∃ a, s=pre 1 a) : ∃ a, mixedWord ks s=pre 1 a := by
  cases ks with
  | nil => simpa [mixedWord] using hs
  | cons h ks =>
    cases h with
    | ordinary j =>
      exact ⟨pre (6*j+1) (4*mixedWord ks s),by simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩
    | zeroTwo i j =>
      exact ⟨pre (6*i+5) (4*pre (6*j+8) (4*mixedWord ks s)),by simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩

/-- A single uniformly resolving suffix lifts through *any* mixed carry
    prefix. The resolver may be a new, independently proved macro. -/
theorem mixedLift (ks : List CarryBlock) (s t c : Nat)
    (hs : ∃ a, s=pre 1 a)
    (base : ∀ k l, nrun c (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*t)))) (k l : Nat) :
    nrun (mixedCost ks+c)
      (d0 (frame k l) (pre 3 (mixedWord ks s))) =
      some (d0 (push110 (2*k) l) (pre 7 (4*mixedOut ks t))) := by
  induction ks generalizing k l with
  | nil => simpa [mixedCost,mixedWord,mixedOut] using base k l
  | cons h ks ih =>
    let u := mixedWord ks s
    obtain ⟨a,ha⟩ : ∃ a, u=pre 1 a := mixedWord_positive ks s hs
    have hb : pre 4 a=pre 3 u := by rw [ha,←pre_add]
    cases h with
    | ordinary j =>
      simp only [mixedCost,mixedWord,mixedOut,←pre_add]
      rw [show 3+(6*j+2)=6*j+5 by omega]
      change nrun (34*j+72+mixedCost ks+c) (d0 (frame k l) (pre (6*j+5) (4*u))) = _
      rw [ha,show 34*j+72+mixedCost ks+c=(14*j+16)+((mixedCost ks+c)+(56+20*j)) by omega,
        nrun_add,mergeRun,Option.bind_some,hb,nrun_add]
      have g := ih j (frame k l)
      change nrun (mixedCost ks+c) (d0 (frame j (frame k l)) (pre 3 u)) = _ at g
      rw [g,Option.bind_some,unwindFrame]
    | zeroTwo i j =>
      simp only [mixedCost,mixedWord,mixedOut,←pre_add]
      rw [show 3+(6*i+6)=6*i+9 by omega]
      change nrun (34*i+34*j+178+mixedCost ks+c)
        (d0 (frame k l) (pre (6*i+9) (4*pre (6*j+8) (4*u)))) = _
      rw [show 34*i+34*j+178+mixedCost ks+c=(14*i+57)+((14*j+23)+((mixedCost ks+c)+(20*j+20*i+98))) by omega,
        nrun_add,zeroScan,Option.bind_some,nrun_add,ha,evenMerge,Option.bind_some,hb,nrun_add]
      have g := ih j (push110 1 (4*push110 (2*i+3) (frame k l)+3))
      change nrun (mixedCost ks+c)
        (d0 (frame j (push110 1 (4*push110 (2*i+3) (frame k l)+3))) (pre 3 u)) = _ at g
      rw [g,Option.bind_some,←push110_add,specialRestore]

/-- Promote any uniform resolver to an empty-left return, with arbitrarily
    many ordinary and zero/two carries preceding it. -/
theorem emptyLeftMixedLift (ks : List CarryBlock) (s t c : Nat)
    (hs : ∃ a, s=pre 1 a)
    (base : ∀ k l, nrun c (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*t)))) :
    nrun (mixedCost ks+c+16)
      (d0 0 (pre 5 (4*mixedWord ks s))) =
      some (d0 0 (pre 7 (4*mixedOut ks t))) := by
  let u := mixedWord ks s
  obtain ⟨a,ha⟩ : ∃ a, u=pre 1 a := mixedWord_positive ks s hs
  change nrun (mixedCost ks+c+16) (d0 0 (pre 5 (4*u))) = _
  rw [ha,show mixedCost ks+c+16=16+(mixedCost ks+c) by omega,nrun_add]
  have g := mergeRun 0 0 a
  simp only [Nat.mul_zero,Nat.zero_add] at g
  rw [g,Option.bind_some]
  have hb : pre 4 a=pre 3 u := by rw [ha,←pre_add]
  rw [hb]
  have h := mixedLift ks s t c hs base 0 0
  simpa [u,push110] using h

#print axioms mixedWord_positive
#print axioms mixedLift
#print axioms emptyLeftMixedLift
end BB6.Agent14Holdout11
