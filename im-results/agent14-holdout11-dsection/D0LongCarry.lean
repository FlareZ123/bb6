import D0ZeroChain
namespace BB6.Agent14Holdout11

/-- Any computation returning one residual 110 frame lifts through an
    arbitrary chain of unaugmented zero-residue runs. -/
theorem zeroChainLift (zs : List Nat) (s c b : Nat)
    (base : ∀ l, nrun c (d0 l s) = some (d0 (zeroFrame 1 l) (2*b))) (l : Nat) :
    nrun (zeroCost zs+c) (d0 l (zeroWord zs s)) =
      some (d0 (zeroFrame 1 l) (2*zeroOut zs b)) := by
  induction zs generalizing l with
  | nil => simpa [zeroCost,zeroWord,zeroOut] using base l
  | cons i zs ih =>
    simp only [zeroCost,zeroWord,zeroOut]
    rw [show 6*i+6=3*(2*i+2) by omega,
      show 34*i+72+zeroCost zs+c=(7*(2*i)+50)+((zeroCost zs+c)+(20*i+22)) by omega,
      nrun_add,zeroScanAny,Option.bind_some,nrun_add,ih,Option.bind_some,popEvenZero]

/-- A two-residue run in unaugmented mode supplies a merge frame to any
    uniformly resolving continuation, then leaves one residual 110. -/
theorem evenTwoLift (j s c x : Nat) (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun c (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x)))) (l : Nat) :
    nrun (c+34*j+65) (d0 l (pre (6*j+8) (4*s))) =
      some (d0 (zeroFrame 1 l) (2*(4*push111100 j (16*x+15)))) := by
  obtain ⟨a,ha⟩ := hs
  have hb : pre 4 a=pre 3 s := by rw [ha,←pre_add]
  rw [ha,show c+34*j+65=(14*j+23)+(c+(42+20*j)) by omega,
    nrun_add,evenMerge,Option.bind_some,hb,nrun_add,base,Option.bind_some,
    ←push110_add,nrun_add]
  have h := sweepRestore 0 (push110 (2*j+1) l) x
  simp only [Nat.mul_zero,Nat.zero_add,push111100] at h
  rw [h,Option.bind_some,push110_add,restorePump,zeroFrame]
  congr 2 <;> omega

/-- A zero/two carry block can contain arbitrarily many consecutive
    intermediate zero-residue runs before its final two-residue run. -/
def longZeroTwoWord (i : Nat) (zs : List Nat) (j s : Nat) : Nat :=
  pre (6*i+6) (4*zeroWord zs (pre (6*j+8) (4*s)))

def longZeroTwoOut (i : Nat) (zs : List Nat) (j x : Nat) : Nat :=
  16*pairHalf i (specialHalf (zeroOut zs (4*push111100 j (16*x+15))))+15

theorem longZeroTwoLift (i : Nat) (zs : List Nat) (j s c x : Nat)
    (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun c (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x)))) (k l : Nat) :
    nrun (zeroCost zs+34*i+34*j+178+c)
      (d0 (frame k l) (pre 3 (longZeroTwoWord i zs j s))) =
      some (d0 (push110 (2*k) l) (pre 7 (4*longZeroTwoOut i zs j x))) := by
  unfold longZeroTwoWord
  rw [←pre_add,show 3+(6*i+6)=6*i+9 by omega,
    show zeroCost zs+34*i+34*j+178+c=(14*i+57)+((zeroCost zs+(c+34*j+65))+(20*i+42+14)) by omega,
    nrun_add,zeroScan,Option.bind_some,nrun_add]
  have h := zeroChainLift zs (pre (6*j+8) (4*s)) (c+34*j+65)
    (4*push111100 j (16*x+15)) (evenTwoLift j s c x hs base) (zeroFrame (2*i+3) (frame k l))
  rw [←zeroFrame,h,Option.bind_some,nrun_add,popOddZero,Option.bind_some,pairHalf_div4]
  have hr : 2*(4*(16*pairHalf i (specialHalf (zeroOut zs (4*push111100 j (16*x+15))))+15))=
    8*longZeroTwoOut i zs j x := by unfold longZeroTwoOut; omega
  rw [hr]
  exact popFrame k l (longZeroTwoOut i zs j x)

/-- Two nested 11 caps consume two triple frames. This is the other parity
    mode of restoration, needed when the inner carry terminates at blank. -/
theorem flatZeroPair (l b : Nat) :
    nrun 22 (d0 (4*zeroFrame 2 l+3) (2*b)) =
      some (d0 (4*l+3) (2*(256*b+204))) := by
  rw [show (22:Nat)=12+10 by decide,nrun_add]
  have hL : 4*zeroFrame 2 l+3=pre 6 (2*push110 1 l) := by simp [zeroFrame,push110,pre]; omega
  rw [hL]
  have h := d0Even 1 (push110 1 l) b
  simp only [Nat.reducePow] at h
  rw [h,Option.bind_some]
  have hL' : 8*push110 1 l+7=pre 5 (2*l) := by simp [push110,pre]; omega
  rw [hL',show 2*(4*(4*b+3))=2*(16*b+12) by omega]
  have g := d0Odd 1 l (16*b+12)
  simp only [Nat.reducePow] at g
  have hR : 2*(4*(4*(16*b+12)+3))=2*(256*b+204) := by omega
  rw [hR] at g
  exact g

def flatZeroHalf (i b : Nat) : Nat := pairHalf i (256*b+204)

theorem popEvenZeroFlat (i l b : Nat) :
    nrun (20*i+22) (d0 (4*zeroFrame (2*i+2) l+3) (2*b)) =
      some (d0 (4*l+3) (2*flatZeroHalf i b)) := by
  rw [show 20*i+22=22+20*i by omega,nrun_add]
  have h : zeroFrame (2*i+2) l=zeroFrame 2 (push110 (2*i) l) := by
    simp only [zeroFrame]; rw [←push110_add,show 2+2*i=2*i+2 by omega]
  rw [h,flatZeroPair,Option.bind_some,flatZeroHalf]
  exact restoreAny i l (256*b+204)

theorem popOddZeroFlat (i l b : Nat) :
    nrun (20*i+22) (d0 (4*zeroFrame (2*i+3) l+3) (2*b)) =
      some (d0 (zeroFrame 1 l) (2*flatZeroHalf i b)) := by
  rw [show 20*i+22=22+20*i by omega,nrun_add]
  have h : zeroFrame (2*i+3) l=zeroFrame 2 (push110 (2*i+1) l) := by
    simp only [zeroFrame]; rw [←push110_add,show 2+(2*i+1)=2*i+3 by omega]
  rw [h,flatZeroPair,Option.bind_some,push110_add,flatZeroHalf,zeroFrame]
  exact restoreAny i (push110 1 l) (256*b+204)

def zeroFlatOut : List Nat → Nat → Nat
  | [],b => b
  | i::is,b => flatZeroHalf i (zeroFlatOut is b)

/-- Lift a flat-cap continuation through arbitrary unaugmented zero scans. -/
theorem zeroFlatLift (zs : List Nat) (s c b : Nat)
    (base : ∀ l, nrun c (d0 l s) = some (d0 (4*l+3) (2*b))) (l : Nat) :
    nrun (zeroCost zs+c) (d0 l (zeroWord zs s)) =
      some (d0 (4*l+3) (2*zeroFlatOut zs b)) := by
  induction zs generalizing l with
  | nil => simpa [zeroCost,zeroWord,zeroFlatOut] using base l
  | cons i zs ih =>
    simp only [zeroCost,zeroWord,zeroFlatOut]
    rw [show 6*i+6=3*(2*i+2) by omega,
      show 34*i+72+zeroCost zs+c=(7*(2*i)+50)+((zeroCost zs+c)+(20*i+22)) by omega,
      nrun_add,zeroScanAny,Option.bind_some,nrun_add,ih,Option.bind_some,popEvenZeroFlat]

/-- A two-residue run followed by a terminal continuation leaves a flat
    cap after restoring two triple frames. -/
theorem evenTwoEndLift (j s c x : Nat) (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun (c+18+20*k) (d0 (frame k l) (pre 3 s)) =
      some (d0 (zeroFrame 1 l) (2*flushOut k x))) (l : Nat) :
    nrun (c+34*j+61) (d0 l (pre (6*j+8) (4*s))) =
      some (d0 (4*l+3) (2*pairHalf 1 (flushOut j x))) := by
  obtain ⟨a,ha⟩ := hs
  have hb : pre 4 a=pre 3 s := by rw [ha,←pre_add]
  rw [ha,show c+34*j+61=(14*j+23)+((c+18+20*j)+20) by omega,
    nrun_add,evenMerge,Option.bind_some,hb,nrun_add,base,Option.bind_some]
  have h : zeroFrame 1 (push110 1 l)=zeroFrame 2 l := by
    simp only [zeroFrame]; rw [←push110_add]
  rw [h]
  exact restoreAny 1 l (flushOut j x)

def longZeroTwoEndOut (i : Nat) (zs : List Nat) (j x : Nat) : Nat :=
  flatZeroHalf i (zeroFlatOut zs (pairHalf 1 (flushOut j x)))

/-- The same arbitrary zero-chain block also lifts a terminal continuation. -/
theorem longZeroTwoEndLift (i : Nat) (zs : List Nat) (j s c x : Nat)
    (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun (c+18+20*k) (d0 (frame k l) (pre 3 s)) =
      some (d0 (zeroFrame 1 l) (2*flushOut k x))) (k l : Nat) :
    nrun (zeroCost zs+34*i+34*j+140+c+18+20*k)
      (d0 (frame k l) (pre 3 (longZeroTwoWord i zs j s))) =
      some (d0 (zeroFrame 1 l) (2*flushOut k (longZeroTwoEndOut i zs j x))) := by
  unfold longZeroTwoWord
  rw [←pre_add,show 3+(6*i+6)=6*i+9 by omega,
    show zeroCost zs+34*i+34*j+140+c+18+20*k=(14*i+57)+((zeroCost zs+(c+34*j+61))+(20*i+22+(18+20*k))) by omega,
    nrun_add,zeroScan,Option.bind_some,nrun_add]
  have h := zeroFlatLift zs (pre (6*j+8) (4*s)) (c+34*j+61)
    (pairHalf 1 (flushOut j x)) (evenTwoEndLift j s c x hs base) (zeroFrame (2*i+3) (frame k l))
  rw [←zeroFrame,h,Option.bind_some,nrun_add,popOddZeroFlat,Option.bind_some,longZeroTwoEndOut]
  exact flushFrame k l (flatZeroHalf i (zeroFlatOut zs (pairHalf 1 (flushOut j x))))

#print axioms longZeroTwoLift
#print axioms longZeroTwoEndLift
end BB6.Agent14Holdout11
