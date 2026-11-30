import D0MixedLift
namespace BB6.Agent14Holdout11

/-- Restore `j` pairs of 110 frames even when the right stack has only
    one known zero bit. The output retains its one-zero representation. -/
def pairTail (j b : Nat) : Nat :=
  match j with
  | 0 => b
  | j+1 => 4*push111100 j (16*b+15)

theorem restorePairsAny (j l b : Nat) :
    nrun (20*j) (d0 (4*push110 (2*j) l+3) (2*b)) =
      some (d0 (4*l+3) (2*pairTail j b)) := by
  cases j with
  | zero => simp [push110,nrun,pairTail]
  | succ j =>
    rw [show 20*(j+1)=20+20*j by omega,nrun_add,
      show 2*(j+1)=2+2*j by omega,push110_add,restorePair,Option.bind_some,
      restorePump]
    simp [pairTail,←Nat.mul_assoc]

/-- A special pair can begin with only one zero on the right. -/
theorem specialPairAny (l b : Nat) :
    nrun 22 (d0 (4*push110 1 (4*push110 1 l+3)+3) (2*b)) =
      some (d0 (4*l+3) (8*(64*b+60))) := by
  rw [show (22:Nat)=10+12 by decide,nrun_add]
  have hL : 4*push110 1 (4*push110 1 l+3)+3=pre 4 (2*(4*push110 1 l+3)) := by simp [push110,pre]; omega
  have g := d0Even 0 (4*push110 1 l+3) b
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at g
  rw [hL,g,Option.bind_some]
  have hL' : 8*(4*push110 1 l+3)+7=pre 7 (2*l) := by simp [push110,pre]; omega
  rw [hL']
  have h := d0Odd 2 l (4*b+3)
  simp only [Nat.reducePow] at h
  have hR : 2*(16*(4*(4*b+3)+3))=8*(64*b+60) := by omega
  rw [hR] at h
  exact h

/-- Sweep an even run of length 4 mod 6, leaving an odd number of
    triple frames; no assumption on the untouched suffix. -/
theorem fourScan (j l b : Nat) :
    nrun (14*j+15) (d0 l (pre (6*j+4) (4*b))) =
      some (d0 (4*push110 (2*j+1) l+3) (2*b)) := by
  rw [show 6*j+4=3*(2*j+1)+1 by omega,pre_add,
    show 14*j+15=7*(2*j+1)+8 by omega,nrun_add,triplePump,Option.bind_some]
  have h : pre 1 (4*b)=4*(2*b)+1 := by simp [pre]; omega
  rw [h,d0Single]

/-- Output of the zero/four resolving block. -/
def zeroFourOut (m j b : Nat) : Nat :=
  push111100 (m+1) (64*pairTail j b+60)

/-- A zero-residue carry can be followed immediately by a four-residue
    run. Both run lengths and the untouched tail are arbitrary. -/
theorem zeroFourResolve (m j k l b : Nat) :
    nrun (34*m+34*j+128)
      (d0 (frame k l) (pre (6*m+9) (4*pre (6*j+4) (4*b)))) =
      some (d0 (push110 (2*k) l) (pre 7 (4*zeroFourOut m j b))) := by
  rw [show 34*m+34*j+128=(14*m+57)+((14*j+15)+(20*j+(22+(20*(m+1)+14)))) by omega,
    nrun_add,zeroScan,Option.bind_some,nrun_add,fourScan,Option.bind_some,nrun_add,
    push110_add,restorePairsAny,Option.bind_some,nrun_add,
    show 2*m+3=1+2*(m+1) by omega,push110_add,specialPairAny,Option.bind_some,
    nrun_add,restorePump,Option.bind_some,popFrame,zeroFourOut]

/-- Arbitrarily many mixed carries may precede a zero/four resolver. -/
theorem emptyLeftZeroFour (ks : List CarryBlock) (m j b : Nat) :
    nrun (mixedCost ks+34*m+34*j+144)
      (d0 0 (pre 5 (4*mixedWord ks (pre (6*m+6) (4*pre (6*j+4) (4*b)))))) =
      some (d0 0 (pre 7 (4*mixedOut ks (zeroFourOut m j b)))) := by
  let s := pre (6*m+6) (4*pre (6*j+4) (4*b))
  have hs : ∃ a, s=pre 1 a := by
    refine ⟨pre (6*m+5) (4*pre (6*j+4) (4*b)),?_⟩
    dsimp [s]
    rw [←pre_add]
    congr 1 <;> omega
  have base (k l : Nat) : nrun (34*m+34*j+128) (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*zeroFourOut m j b))) := by
    dsimp [s]
    rw [←pre_add,show 3+(6*m+6)=6*m+9 by omega]
    exact zeroFourResolve m j k l b
  have h := emptyLeftMixedLift ks s (zeroFourOut m j b) (34*m+34*j+128) hs base
  dsimp [s] at h
  rw [show mixedCost ks+34*m+34*j+144=mixedCost ks+(34*m+34*j+128)+16 by omega]
  exact h

#print axioms emptyLeftZeroFour
#print axioms restorePairsAny
#print axioms specialPairAny
#print axioms fourScan
#print axioms zeroFourResolve
end BB6.Agent14Holdout11
