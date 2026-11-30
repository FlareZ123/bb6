import D0CapGrammar
namespace BB6.Agent14Holdout11
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- A zero-residue run followed by one zero rewrites the next run by
    four extra ones in augmented mode. The residual triple count depends
    on the parity of the original sweep. -/
theorem zeroOneJump (p l s : Nat) :
    nrun (7*p+28) (d0 l (pre (3*(p+2)) (2*s))) =
      some (d0 (push110 p l) (pre 3 (pre 4 s))) := by
  rw [show 7*p+28=7*(p+2)+14 by omega,nrun_add,triplePump,Option.bind_some,backTwo,←pre_add]

theorem augZeroOneTerminal {s c x : Nat} (m : Nat) (h : AugNormal (pre 4 s) c x) :
    AugTerminal (pre (6*m+6) (2*s)) (c+34*m+35) (pairHalf m (4*x)) := by
  intro l
  rw [←pre_add,show 3+(6*m+6)=3*((2*m+1)+2) by omega,
    show c+34*m+35=(7*(2*m+1)+28)+(c+20*m) by omega,nrun_add,zeroOneJump,Option.bind_some,
    nrun_add,h _,Option.bind_some,push110_add,show 8*x=2*(4*x) by omega]
  exact restoreAny m (push110 1 l) (4*x)

theorem augZeroOneNormal {s c x : Nat} (m : Nat) (h : AugTerminal (pre 4 s) c x) :
    AugNormal (pre (6*m+6) (2*s)) (c+34*m+55) (16*pairHalf m x+15) := by
  intro l
  rw [←pre_add,show 3+(6*m+6)=3*((2*m+1)+2) by omega,
    show c+34*m+55=(7*(2*m+1)+28)+(c+20*(m+1)) by omega,nrun_add,zeroOneJump,Option.bind_some,
    nrun_add,h _,Option.bind_some,zeroFrame,←push110_add,show 1+(2*m+1)=2*(m+1) by omega,
    ←zeroFrame,restoreAny,pairHalf_div4]
  congr 2 <;> omega

theorem plainZeroOneTerminal {s c x : Nat} (m : Nat) (h : AugNormal (pre 4 s) c x) :
    PlainTerminal (pre (6*m+6) (2*s)) (c+34*m+28) (pairHalf m (4*x)) := by
  intro l
  rw [show 6*m+6=3*(2*m+2) by omega,
    show c+34*m+28=(7*(2*m)+28)+(c+20*m) by omega,nrun_add,zeroOneJump,Option.bind_some,
    nrun_add,h _,Option.bind_some,show 8*x=2*(4*x) by omega,←zeroFrame,restoreAny]

theorem plainZeroOneNormal {s c x : Nat} (m : Nat) (h : AugTerminal (pre 4 s) c x) :
    PlainNormal (pre (6*m+6) (2*s)) (c+34*m+28) (pairHalf m x) := by
  intro l
  rw [show 6*m+6=3*(2*m+2) by omega,
    show c+34*m+28=(7*(2*m)+28)+(c+20*m) by omega,nrun_add,zeroOneJump,Option.bind_some,
    nrun_add,h _,Option.bind_some,zeroFrame,←push110_add,show 1+2*m=2*m+1 by omega,push110_add]
  exact restoreAny m (push110 1 l) x

/-- The exceptional unaugmented two-one run has no triple frame to
    unwind. It still shifts the next positive run by three ones. -/
theorem shortMerge (l s : Nat) (hs : ∃ a,s=pre 1 a) :
    nrun 9 (d0 l (pre 2 (4*s))) = some (d0 (2*l) (pre 3 s)) := by
  obtain ⟨a,ha⟩ := hs
  rw [ha,show pre 2 (4*pre 1 a)=32*a+19 by simp [pre]; omega,d0Merge,←pre_add]
  congr 2 <;> simp [pre] <;> omega

theorem plainShortTerminal {s c x : Nat} (hs : ∃ a,s=pre 1 a) (h : AugTerminal s c x) :
    PlainTerminal (pre 2 (4*s)) (c+27) (16*x+15) := by
  intro l
  rw [show c+27=9+(c+18) by omega,nrun_add,shortMerge l s hs,Option.bind_some,nrun_add,h _,Option.bind_some,
    show (18:Nat)=10+8 by decide,nrun_add]
  have he : zeroFrame 1 (2*l)=pre 4 (2*(2*l)) := by simp [zeroFrame,push110,pre]; omega
  rw [he]
  have g := d0Even 0 (2*l) x
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at g
  rw [g,Option.bind_some,show 8*(2*l)+7=pre 3 (2*l) by simp [pre]; omega]
  have q := d0Odd 0 l (4*x+3)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at q
  rw [q]
  congr 2 <;> omega

/-- In the normal mode a short two-one merge restarts the computation on
    its own output, increasing the immediately preceding zero frame by
    two triples. This is a genuine two-pass case. -/
theorem shortTwoRestart {s c x : Nat} (p l : Nat)
    (hs : ∃ a,s=pre 1 a) (h : AugNormal s c x) :
    nrun (c+82) (d0 (zeroFrame (p+1) l) (pre 2 (4*s))) =
      some (d0 (zeroFrame (p+3) l) x) := by
  rw [show c+82=9+(c+(16+57)) by omega,nrun_add,shortMerge _ _ hs,Option.bind_some,
    nrun_add,h _,Option.bind_some,nrun_add]
  have he : zeroFrame (p+1) l=pre 4 (2*push110 p l) := by simp [zeroFrame,push110,pre]; omega
  have hL : 4*(2*zeroFrame (p+1) l)+3=pre 2 (2*pre 4 (2*push110 p l)) := by
    rw [he]; simp [pre]; omega
  rw [hL,show 8*x=2*(4*x) by omega]
  have q := d0Back 4 (push110 p l) (4*x)
  simp only [Nat.reduceAdd] at q
  rw [q,Option.bind_some]
  have g := zeroScanAny 1 (push110 p l) x
  simp only [Nat.reduceAdd,Nat.reduceMul] at g
  rw [g,zeroFrame,←push110_add,show 3+p=p+3 by omega]
  rfl

/-- A zero/short-two pair can be resolved by parsing the first-pass output
    in plain mode. The two clocks and two output maps compose exactly. -/
theorem augZeroShortNormal {s c x d b : Nat} (m : Nat)
    (hs : ∃ a,s=pre 1 a) (h : AugNormal s c x) (g : PlainNormal x d b) :
    AugNormal (pre (6*m+6) (4*pre 2 (4*s))) (c+d+34*m+201)
      (16*pairHalf (m+1) (specialHalf b)+15) := by
  intro l
  rw [←pre_add,show 3+(6*m+6)=6*m+9 by omega,
    show c+d+34*m+201=(14*m+57)+((c+82)+(d+(20*(m+1)+42))) by omega,
    nrun_add,zeroScan,Option.bind_some,←zeroFrame,nrun_add,show 2*m+3=(2*m+2)+1 by omega,
    shortTwoRestart _ _ hs h,Option.bind_some,nrun_add,g _,Option.bind_some,
    show 2*m+2+3=2*(m+1)+3 by omega,popOddZero,pairHalf_div4]
  have he : 2*(4*(16*pairHalf (m+1) (specialHalf b)+15))=8*(16*pairHalf (m+1) (specialHalf b)+15) := by omega
  rw [he]

theorem augZeroShortTerminal {s c x d b : Nat} (m : Nat)
    (hs : ∃ a,s=pre 1 a) (h : AugNormal s c x) (g : PlainTerminal x d b) :
    AugTerminal (pre (6*m+6) (4*pre 2 (4*s))) (c+d+34*m+181) (flatZeroHalf (m+1) b) := by
  intro l
  rw [←pre_add,show 3+(6*m+6)=6*m+9 by omega,
    show c+d+34*m+181=(14*m+57)+((c+82)+(d+(20*(m+1)+22))) by omega,
    nrun_add,zeroScan,Option.bind_some,←zeroFrame,nrun_add,show 2*m+3=(2*m+2)+1 by omega,
    shortTwoRestart _ _ hs h,Option.bind_some,nrun_add,g _,Option.bind_some,
    show 2*m+2+3=2*(m+1)+3 by omega,popOddZeroFlat]

theorem plainZeroShortNormal {s c x d b : Nat} (m : Nat)
    (hs : ∃ a,s=pre 1 a) (h : AugNormal s c x) (g : PlainNormal x d b) :
    PlainNormal (pre (6*m+6) (4*pre 2 (4*s))) (c+d+34*m+174)
      (pairHalf (m+1) (specialHalf b)) := by
  intro l
  rw [show 6*m+6=3*(2*m+2) by omega,
    show c+d+34*m+174=(7*(2*m)+50)+((c+82)+(d+(20*(m+1)+22))) by omega,
    nrun_add,zeroScanAny,Option.bind_some,nrun_add,show 2*m+2=(2*m+1)+1 by omega,
    shortTwoRestart _ _ hs h,Option.bind_some,nrun_add,g _,Option.bind_some,
    show 2*m+1+3=2*(m+1)+2 by omega,popEvenZero]

theorem plainZeroShortTerminal {s c x d b : Nat} (m : Nat)
    (hs : ∃ a,s=pre 1 a) (h : AugNormal s c x) (g : PlainTerminal x d b) :
    PlainTerminal (pre (6*m+6) (4*pre 2 (4*s))) (c+d+34*m+174) (flatZeroHalf (m+1) b) := by
  intro l
  rw [show 6*m+6=3*(2*m+2) by omega,
    show c+d+34*m+174=(7*(2*m)+50)+((c+82)+(d+(20*(m+1)+22))) by omega,
    nrun_add,zeroScanAny,Option.bind_some,nrun_add,show 2*m+2=(2*m+1)+1 by omega,
    shortTwoRestart _ _ hs h,Option.bind_some,nrun_add,g _,Option.bind_some,
    show 2*m+1+3=2*(m+1)+2 by omega,popEvenZeroFlat]

#print axioms shortTwoRestart
#print axioms augZeroShortNormal
#print axioms augZeroShortTerminal
#print axioms plainZeroShortNormal
#print axioms augZeroOneTerminal
end BB6.Agent14Holdout11
