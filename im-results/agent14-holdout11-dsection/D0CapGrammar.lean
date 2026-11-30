import D0GapFrames
namespace BB6.Agent14Holdout11

/-- These four interfaces retain *any* left continuation, even one that
    is not a merge frame. The augmented modes consume three extra ones. -/
def AugNormal (s c x : Nat) : Prop :=
  ∀ l, nrun c (d0 l (pre 3 s)) = some (d0 (4*l+3) (8*x))
def AugTerminal (s c x : Nat) : Prop :=
  ∀ l, nrun c (d0 l (pre 3 s)) = some (d0 (zeroFrame 1 l) (2*x))
def PlainNormal (s c x : Nat) : Prop :=
  ∀ l, nrun c (d0 l s) = some (d0 (zeroFrame 1 l) (2*x))
def PlainTerminal (s c x : Nat) : Prop :=
  ∀ l, nrun c (d0 l s) = some (d0 (4*l+3) (2*x))

/-- Recover the earlier frame-specific normal interface. -/
theorem AugNormal.toFrame {s c x : Nat} (h : AugNormal s c x) (k l : Nat) :
    nrun (c+14) (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x))) := by
  rw [nrun_add,h _,Option.bind_some,popFrame]

theorem AugTerminal.toFrame {s c x : Nat} (h : AugTerminal s c x) (k l : Nat) :
    nrun (c+18+20*k) (d0 (frame k l) (pre 3 s)) =
      some (d0 (zeroFrame 1 l) (2*flushOut k x)) := by
  rw [show c+18+20*k=c+(18+20*k) by omega,nrun_add,h _,Option.bind_some,zeroFrame,flushFrame]
  rfl

theorem augFour (m b : Nat) :
    AugNormal (pre (6*m+4) (4*b)) (34*m+42) (push111100 m (16*b+15)) := by
  intro l
  rw [←pre_add,show 3+(6*m+4)=6*m+7 by omega,sweepRestore]

theorem plainFour (m b : Nat) :
    PlainNormal (pre (6*m+4) (4*b)) (34*m+15) (pairHalf m b) :=
  fun l => evenFourOne m l b

/-- A terminal zero-residue run with at least three zeros can leave an
    arbitrary unexamined right suffix. This includes an internal gap. -/
theorem augZeroEnd (m b : Nat) :
    AugTerminal (pre (6*m+6) (8*b)) (34*m+77) (pairHalf (m+1) b) := by
  intro l
  rw [←pre_add,show 3+(6*m+6)=6*m+9 by omega,
    show 8*b=4*(2*b) by omega,show 34*m+77=(14*m+57)+20*(m+1) by omega,
    nrun_add,zeroScan,Option.bind_some,←zeroFrame,
    show 2*m+3=2*(m+1)+1 by omega]
  unfold zeroFrame
  rw [push110_add]
  exact restoreAny (m+1) (push110 1 l) b

theorem plainZeroEnd (m b : Nat) :
    PlainTerminal (pre (6*m+6) (8*b)) (34*m+70) (pairHalf (m+1) b) := by
  intro l
  rw [show 6*m+6=3*(2*m+2) by omega,show 8*b=4*(2*b) by omega,
    show 34*m+70=(7*(2*m)+50)+20*(m+1) by omega,nrun_add,zeroScanAny,Option.bind_some,
    show 2*m+2=2*(m+1) by omega,restoreAny]

/-- Four-gap jump followed by two triples puts the next suffix in the
    augmented mode. No assumptions on the next suffix are required. -/
theorem gapAugment (p l s : Nat) :
    nrun (7*p+48) (d0 l (pre (3*(p+1)+2) (16*s))) =
      some (d0 (push110 (p+2) l) (pre 3 s)) := by
  rw [show 7*p+48=(7*p+34)+14 by omega,nrun_add,gapFourJump,Option.bind_some,
    show 9=3*2+3 by decide,pre_add,show (14:Nat)=7*2 by decide,triplePump,←push110_add,
    show 2+p=p+2 by omega]

/-- Four-gap ordinary augmented carry. Unlike a two-gap carry this
    does not create a merge frame; it creates an even triple-frame group. -/
theorem augGapNormal {s c x : Nat} (m : Nat) (h : AugNormal s c x) :
    AugNormal (pre (6*m+2) (16*s)) (c+34*m+68) (push111100 (m+1) x) := by
  intro l
  rw [←pre_add,show 3+(6*m+2)=3*(2*m+1)+2 by omega,
    show c+34*m+68=(7*(2*m)+48)+(c+20*(m+1)) by omega,nrun_add,gapAugment,Option.bind_some,
    nrun_add,h _,Option.bind_some,show 2*m+2=2*(m+1) by omega,restorePump]

theorem augGapTerminal {s c x : Nat} (m : Nat) (h : AugTerminal s c x) :
    AugTerminal (pre (6*m+2) (16*s)) (c+34*m+68) (pairHalf (m+1) x) := by
  intro l
  rw [←pre_add,show 3+(6*m+2)=3*(2*m+1)+2 by omega,
    show c+34*m+68=(7*(2*m)+48)+(c+20*(m+1)) by omega,nrun_add,gapAugment,Option.bind_some,
    nrun_add,h _,Option.bind_some,zeroFrame,←push110_add,show 1+(2*m+2)=2*(m+1)+1 by omega,push110_add]
  exact restoreAny (m+1) (push110 1 l) x

/-- Four-gap unaugmented carry creates an odd triple-frame group. -/
theorem plainGapNormal {s c x : Nat} (m : Nat) (h : AugNormal s c x) :
    PlainNormal (pre (6*m+8) (16*s)) (c+34*m+75) (pairHalf (m+1) (4*x)) := by
  intro l
  rw [show 6*m+8=3*((2*m+1)+1)+2 by omega,
    show c+34*m+75=(7*(2*m+1)+48)+(c+20*(m+1)) by omega,nrun_add,gapAugment,Option.bind_some,
    nrun_add,h _,Option.bind_some,show 2*m+1+2=2*(m+1)+1 by omega,push110_add,
    show 8*x=2*(4*x) by omega]
  exact restoreAny (m+1) (push110 1 l) (4*x)

theorem plainGapTerminal {s c x : Nat} (m : Nat) (h : AugTerminal s c x) :
    PlainTerminal (pre (6*m+8) (16*s)) (c+34*m+95) (pairHalf (m+2) x) := by
  intro l
  rw [show 6*m+8=3*((2*m+1)+1)+2 by omega,
    show c+34*m+95=(7*(2*m+1)+48)+(c+20*(m+2)) by omega,nrun_add,gapAugment,Option.bind_some,
    nrun_add,h _,Option.bind_some,zeroFrame,←push110_add,show 1+(2*m+1+2)=2*(m+2) by omega]
  exact restoreAny (m+2) l x

/-- An arbitrary zero/two-gap scan in plain mode preserves the inner
    mode, with parity-sensitive restoration. -/
theorem plainZeroNormal {s c x : Nat} (m : Nat) (h : PlainNormal s c x) :
    PlainNormal (pre (6*m+6) (4*s)) (c+34*m+72) (pairHalf m (specialHalf x)) := by
  intro l
  rw [show 6*m+6=3*(2*m+2) by omega,
    show c+34*m+72=(7*(2*m)+50)+(c+(20*m+22)) by omega,
    nrun_add,zeroScanAny,Option.bind_some,nrun_add,h _,Option.bind_some,popEvenZero]

theorem plainZeroTerminal {s c x : Nat} (m : Nat) (h : PlainTerminal s c x) :
    PlainTerminal (pre (6*m+6) (4*s)) (c+34*m+72) (flatZeroHalf m x) := by
  intro l
  rw [show 6*m+6=3*(2*m+2) by omega,
    show c+34*m+72=(7*(2*m)+50)+(c+(20*m+22)) by omega,
    nrun_add,zeroScanAny,Option.bind_some,nrun_add,h _,Option.bind_some,popEvenZeroFlat]

/-- Augmented zero/two-gap scan switches to plain mode. -/
theorem augZeroNormal {s c x : Nat} (m : Nat) (h : PlainNormal s c x) :
    AugNormal (pre (6*m+6) (4*s)) (c+34*m+99) (16*pairHalf m (specialHalf x)+15) := by
  intro l
  rw [←pre_add,show 3+(6*m+6)=6*m+9 by omega,
    show c+34*m+99=(14*m+57)+(c+(20*m+42)) by omega,nrun_add,zeroScan,Option.bind_some,
    ←zeroFrame,nrun_add,h _,Option.bind_some,popOddZero,pairHalf_div4]
  congr 2 <;> omega

theorem augZeroTerminal {s c x : Nat} (m : Nat) (h : PlainTerminal s c x) :
    AugTerminal (pre (6*m+6) (4*s)) (c+34*m+79) (flatZeroHalf m x) := by
  intro l
  rw [←pre_add,show 3+(6*m+6)=6*m+9 by omega,
    show c+34*m+79=(14*m+57)+(c+(20*m+22)) by omega,nrun_add,zeroScan,Option.bind_some,
    ←zeroFrame,nrun_add,h _,Option.bind_some,popOddZeroFlat]

/-- A one-zero gap after an augmented four-residue run switches to plain
    mode and reverses the choice of output parity. -/
theorem augOneGapTerminal {s c x : Nat} (m : Nat) (h : PlainNormal s c x) :
    AugTerminal (pre (6*m+4) (2*s)) (c+34*m+44) (pairHalf m (specialHalf x)) := by
  intro l
  rw [←pre_add,show 3+(6*m+4)=3*(2*m+2)+1 by omega,
    show c+34*m+44=(7*(2*m+2)+8)+(c+(20*m+22)) by omega,
    nrun_add,oneGapScan,Option.bind_some,nrun_add,h _,Option.bind_some,popEvenZero]

theorem augOneGapNormal {s c x : Nat} (m : Nat) (h : PlainTerminal s c x) :
    AugNormal (pre (6*m+4) (2*s)) (c+34*m+44) (flatZeroHalf m x / 4) := by
  intro l
  rw [←pre_add,show 3+(6*m+4)=3*(2*m+2)+1 by omega,
    show c+34*m+44=(7*(2*m+2)+8)+(c+(20*m+22)) by omega,
    nrun_add,oneGapScan,Option.bind_some,nrun_add,h _,Option.bind_some,popEvenZeroFlat]
  have hh : flatZeroHalf m x % 4 = 0 := by
    cases m with
    | zero => simp [flatZeroHalf,pairHalf]; omega
    | succ m => simp [flatZeroHalf,pairHalf]; omega
  congr 2 <;> omega

/-- Ordinary two-gap carry preserves the augmented mode. -/
theorem augTwoNormal {s c x : Nat} (m : Nat) (hs : ∃ a,s=pre 1 a)
    (h : AugNormal s c x) :
    AugNormal (pre (6*m+2) (4*s)) (c+34*m+72) (push111100 m (16*x+15)) := by
  intro l
  obtain ⟨a,ha⟩ := hs
  have hb : pre 4 a=pre 3 s := by rw [ha,←pre_add]
  rw [←pre_add,show 3+(6*m+2)=6*m+5 by omega,ha,
    show c+34*m+72=(14*m+16)+((c+14)+(42+20*m)) by omega,nrun_add,mergeRun,Option.bind_some,hb,
    nrun_add,h.toFrame,Option.bind_some,nrun_add]
  have g := sweepRestore 0 (push110 (2*m) l) x
  simp only [Nat.mul_zero,Nat.zero_add,push111100] at g
  rw [g,Option.bind_some,restorePump]

theorem augTwoTerminal {s c x : Nat} (m : Nat) (hs : ∃ a,s=pre 1 a)
    (h : AugTerminal s c x) :
    AugTerminal (pre (6*m+2) (4*s)) (c+34*m+34) (flushOut m x) := by
  intro l
  obtain ⟨a,ha⟩ := hs
  have hb : pre 4 a=pre 3 s := by rw [ha,←pre_add]
  rw [←pre_add,show 3+(6*m+2)=6*m+5 by omega,ha,
    show c+34*m+34=(14*m+16)+(c+18+20*m) by omega,nrun_add,mergeRun,Option.bind_some,hb]
  exact h.toFrame m l

/-- The ordinary two-gap carry in plain mode switches to augmented mode. -/
theorem plainTwoNormal {s c x : Nat} (m : Nat) (hs : ∃ a,s=pre 1 a)
    (h : AugNormal s c x) :
    PlainNormal (pre (6*m+8) (4*s)) (c+34*m+79) (4*push111100 m (16*x+15)) := by
  intro l
  rw [show c+34*m+79=(c+14)+34*m+65 by omega]
  exact evenTwoLift m s (c+14) x hs h.toFrame l

theorem plainTwoTerminal {s c x : Nat} (m : Nat) (hs : ∃ a,s=pre 1 a)
    (h : AugTerminal s c x) :
    PlainTerminal (pre (6*m+8) (4*s)) (c+34*m+61) (pairHalf 1 (flushOut m x)) := by
  intro l
  exact evenTwoEndLift m s c x hs h.toFrame l

/-- A one-gap plain scan with at least seven ones leaves an odd frame.
    Its mode is reversed on restoration. -/
theorem plainOneGapNormal {s c x : Nat} (m : Nat) (h : PlainTerminal s c x) :
    PlainNormal (pre (6*m+10) (2*s)) (c+34*m+51) (flatZeroHalf m x) := by
  intro l
  rw [show 6*m+10=3*(2*m+3)+1 by omega,
    show c+34*m+51=(7*(2*m+3)+8)+(c+(20*m+22)) by omega,
    nrun_add,oneGapScan,Option.bind_some,nrun_add,h _,Option.bind_some,popOddZeroFlat]

theorem plainOneGapTerminal {s c x : Nat} (m : Nat) (h : PlainNormal s c x) :
    PlainTerminal (pre (6*m+10) (2*s)) (c+34*m+71) (pairHalf (m+1) (specialHalf x)) := by
  intro l
  rw [show 6*m+10=3*(2*m+3)+1 by omega,
    show c+34*m+71=(7*(2*m+3)+8)+(c+(20*m+42)) by omega,
    nrun_add,oneGapScan,Option.bind_some,nrun_add,h _,Option.bind_some,popOddZero]

theorem plainFourOneGap {s c x : Nat} (h : PlainNormal s c x) :
    PlainTerminal (pre 4 (2*s)) (c+37) (specialHalf x) := by
  intro l
  rw [show 4=3*1+1 by decide,
    show c+37=(7*1+8)+(c+22) by omega,nrun_add,oneGapScan,Option.bind_some,
    nrun_add,h _,Option.bind_some,specialPairAny]

/-- A terminal augmented two-residue run has at least four zeros.
    A six-zero gap includes an arbitrary unseen suffix. -/
theorem augTwoEnd (m b : Nat) :
    AugTerminal (pre (6*m+2) (128*b)) (34*m+111) (pairHalf (m+1) b) := by
  intro l
  rw [←pre_add,show 3+(6*m+2)=3*(2*m+1)+2 by omega,
    show 128*b=64*(2*b) by omega,
    show 34*m+111=(7*(2*m)+91)+20*(m+1) by omega,nrun_add,gapScanAny,Option.bind_some,
    zeroFrame,show 2*m+3=2*(m+1)+1 by omega,push110_add]
  exact restoreAny (m+1) (push110 1 l) b

theorem plainTwoEnd (m b : Nat) :
    PlainTerminal (pre (6*m+8) (128*b)) (34*m+138) (pairHalf (m+2) b) := by
  intro l
  rw [show 6*m+8=3*((2*m+1)+1)+2 by omega,
    show 128*b=64*(2*b) by omega,
    show 34*m+138=(7*(2*m+1)+91)+20*(m+2) by omega,nrun_add,gapScanAny,Option.bind_some,
    show 2*m+1+3=2*(m+2) by omega,restoreAny]

/-- Start the augmented parser at the actual empty-left section. -/
theorem emptyLeftCapNormal {s c x : Nat} (hs : ∃ a,s=pre 1 a) (h : AugNormal s c x) :
    nrun (c+30) (d0 0 (pre 5 (4*s))) = some (d0 0 (pre 7 (4*x))) := by
  have g := emptyLeftLongLift [] s (c+14) x hs h.toFrame
  simpa only [longCost,longWord,longOut,Nat.zero_add,show c+14+16=c+30 by omega] using g

theorem emptyLeftCapTerminal {s c x : Nat} (hs : ∃ a,s=pre 1 a) (h : AugTerminal s c x) :
    nrun (c+64) (d0 0 (pre 5 (4*s))) = some (d0 0 (pre 13 x)) := by
  have g := emptyLeftLongTerminal [] s c x hs h.toFrame
  simpa only [longEndCost,longWord,longEndOut,Nat.zero_add] using g

#print axioms emptyLeftCapNormal
#print axioms emptyLeftCapTerminal
#print axioms augGapNormal
#print axioms plainGapTerminal
#print axioms augOneGapNormal
#print axioms plainFourOneGap
#print axioms augTwoNormal
#print axioms plainTwoTerminal
end BB6.Agent14Holdout11
