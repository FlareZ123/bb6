import D0Mixed
namespace BB6.Agent14Holdout11

/-- Half of the even right stack after paired left restoration. -/
def pairHalf : Nat → Nat → Nat
  | 0,b => b
  | n+1,b => 64*pairHalf n b+60

def specialHalf (b : Nat) : Nat := 256*b+240

def zeroFrame (p l : Nat) : Nat := 4*push110 p l+3

theorem pairHalf_add (n m b : Nat) : pairHalf (n+m) b=pairHalf n (pairHalf m b) := by
  induction n with
  | zero => simp [pairHalf]
  | succ n ih => rw [show n+1+m=(n+m)+1 by omega,pairHalf,pairHalf,ih]

theorem pairHalf_succ_right (m b : Nat) : pairHalf m (64*b+60)=pairHalf (m+1) b := by
  rw [pairHalf_add]; rfl

theorem pairHalf_div4 (m b : Nat) : pairHalf (m+1) b=4*(16*pairHalf m b+15) := by
  simp [pairHalf]; omega

/-- Unlike restorePump, no multiple-of-eight restriction on input. -/
theorem restoreAny (m l b : Nat) :
    nrun (20*m) (d0 (zeroFrame (2*m) l) (2*b)) =
      some (d0 (4*l+3) (2*pairHalf m b)) := by
  induction m generalizing b with
  | zero => simp [pairHalf,zeroFrame,push110,nrun]
  | succ m ih =>
    rw [show 20*(m+1)=20+20*m by omega,nrun_add,zeroFrame,
      show 2*(m+1)=2+2*m by omega,push110_add,restorePair,Option.bind_some,
      show 8*(16*b+15)=2*(64*b+60) by omega]
    change nrun (20*m) (d0 (zeroFrame (2*m) l) (2*(64*b+60))) = _
    rw [ih,pairHalf_succ_right]

/-- Consume an odd top frame's last 110 and the first 110 of a lower
    zero frame, with arbitrary even right stack. -/
theorem specialPairAny (l b : Nat) :
    nrun 22 (d0 (zeroFrame 1 (zeroFrame 1 l)) (2*b)) =
      some (d0 (4*l+3) (2*specialHalf b)) := by
  rw [show (22:Nat)=10+12 by decide,nrun_add]
  have h := d0Even 0 (zeroFrame 1 l) b
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at h
  have hL : zeroFrame 1 (zeroFrame 1 l)=pre 4 (2*zeroFrame 1 l) := by
    simp only [zeroFrame,push110,pre]; omega
  rw [hL,h,Option.bind_some]
  have g := d0Odd 2 l (4*b+3)
  simp only [Nat.reducePow] at g
  have hL' : 8*zeroFrame 1 l+7=pre 7 (2*l) := by
    simp only [zeroFrame,push110,pre]; omega
  rw [hL']
  have hR : 2*(16*(4*(4*b+3)+3))=2*specialHalf b := by
    unfold specialHalf; omega
  rw [hR] at g
  exact g

/-- A scan of a run 0 mod 3 of at least six ones, followed by two zeros.
    It leaves a zero frame and the next run untouched. -/
theorem zeroScanAny (p l t : Nat) :
    nrun (7*p+50) (d0 l (pre (3*(p+2)) (4*t))) =
      some (d0 (zeroFrame (p+2) l) t) := by
  rw [show 7*p+50=7*(p+2)+(14+(14+8)) by omega,nrun_add,triplePump,Option.bind_some,nrun_add,
    show 4*t=2*(2*t) by omega,backTwo,Option.bind_some,nrun_add]
  have hp : pre 7 (2*t)=pre (3*2) (pre 1 (2*t)) := by rw [←pre_add]
  rw [hp,show (14:Nat)=7*2 by decide,triplePump,Option.bind_some,←push110_add]
  have h : pre 1 (2*t)=4*t+1 := by simp [pre]; omega
  rw [h,d0Single,show 2+p=p+2 by omega,zeroFrame]

/-- Full sweep of the unaugmented resolving run 6j+4, then restoration
    of all but one of its left 110 frames. -/
theorem evenFourOne (j l b : Nat) :
    nrun (34*j+15) (d0 l (pre (6*j+4) (4*b))) =
      some (d0 (zeroFrame 1 l) (2*pairHalf j b)) := by
  rw [show 6*j+4=3*(2*j+1)+1 by omega,pre_add,
    show 34*j+15=7*(2*j+1)+(8+20*j) by omega,nrun_add,triplePump,Option.bind_some,nrun_add]
  have h := d0Single (push110 (2*j+1) l) (2*b)
  have hr : pre 1 (4*b)=4*(2*b)+1 := by simp [pre]; omega
  rw [hr,h,Option.bind_some,push110_add]
  exact restoreAny j (push110 1 l) b

/-- A completed scan of the next (even-count) zero frame can be unwound
    to exactly the preceding frame's left shape, preserving a general
    right suffix. -/
theorem popEvenZero (i l b : Nat) :
    nrun (20*i+22) (d0 (zeroFrame 1 (zeroFrame (2*i+2) l)) (2*b)) =
      some (d0 (zeroFrame 1 l) (2*pairHalf i (specialHalf b))) := by
  rw [show 20*i+22=22+20*i by omega,nrun_add]
  have hh : zeroFrame (2*i+2) l=zeroFrame 1 (push110 (2*i+1) l) := by
    simp only [zeroFrame]; rw [←push110_add]; rw [show 1+(2*i+1)=2*i+2 by omega]
  rw [hh,specialPairAny,Option.bind_some,push110_add]
  exact restoreAny i (push110 1 l) (specialHalf b)

/-- Extra consecutive unaugmented zero-residue runs, all with two-zero gaps. -/
def zeroWord : List Nat → Nat → Nat
  | [],t => t
  | i::is,t => pre (6*i+6) (4*zeroWord is t)

def zeroCost : List Nat → Nat
  | [] => 0
  | i::is => 34*i+72+zeroCost is

def zeroOut : List Nat → Nat → Nat
  | [],b => b
  | i::is,b => pairHalf i (specialHalf (zeroOut is b))

/-- Resolve a chain of arbitrarily many consecutive unaugmented zero
    scans followed by a resolving even run, with arbitrary left tail. -/
theorem zeroChainFrom (ks : List Nat) (j l b : Nat) :
    nrun (zeroCost ks+34*j+15) (d0 l (zeroWord ks (pre (6*j+4) (4*b)))) =
      some (d0 (zeroFrame 1 l) (2*zeroOut ks (pairHalf j b))) := by
  induction ks generalizing l with
  | nil => simpa [zeroWord,zeroCost,zeroOut] using evenFourOne j l b
  | cons i ks ih =>
    simp only [zeroWord,zeroCost,zeroOut]
    rw [show 6*i+6=3*(2*i+2) by omega,
      show 34*i+72+zeroCost ks+34*j+15=(7*(2*i)+50)+((zeroCost ks+34*j+15)+(20*i+22)) by omega,
      nrun_add,zeroScanAny,Option.bind_some,nrun_add,ih,Option.bind_some,popEvenZero]

/-- Restore the bottom (odd-count) zero frame. -/
theorem popOddZero (i l b : Nat) :
    nrun (20*i+42) (d0 (zeroFrame 1 (zeroFrame (2*i+3) l)) (2*b)) =
      some (d0 (4*l+3) (2*pairHalf (i+1) (specialHalf b))) := by
  rw [show 20*i+42=22+20*(i+1) by omega,nrun_add]
  have hh : zeroFrame (2*i+3) l=zeroFrame 1 (push110 (2*(i+1)) l) := by
    simp only [zeroFrame]; rw [←push110_add]; rw [show 1+2*(i+1)=2*i+3 by omega]
  rw [hh,specialPairAny,Option.bind_some]
  exact restoreAny (i+1) l (specialHalf b)

def zeroResolveHalf (i : Nat) (ks : List Nat) (j b : Nat) : Nat :=
  pairHalf (i+1) (specialHalf (zeroOut ks (pairHalf j b)))

/-- A zero-residue carry in augmented mode can cross any number of
    further zero-residue runs before an even resolving run. -/
theorem zeroChainResolve (i j l b : Nat) (ks : List Nat) :
    nrun (zeroCost ks+34*i+34*j+114)
      (d0 l (pre (6*i+9) (4*zeroWord ks (pre (6*j+4) (4*b))))) =
      some (d0 (4*l+3) (2*zeroResolveHalf i ks j b)) := by
  rw [show 6*i+9=3*(2*i+1+2) by omega,
    show zeroCost ks+34*i+34*j+114=(7*(2*i+1)+50)+((zeroCost ks+34*j+15)+(20*i+42)) by omega,
    nrun_add,zeroScanAny,Option.bind_some,nrun_add,show 2*i+1+2=2*i+3 by omega,
    zeroChainFrom,Option.bind_some,popOddZero]
  rfl

/-- A positive terminal suffix remains positive under any mixed carry prefix. -/
theorem mixedWord_positive_of (ks : List CarryBlock) (t : Nat)
    (ht : ∃ a,t=pre 1 a) : ∃ a,mixedWord ks t=pre 1 a := by
  cases ks with
  | nil => simpa [mixedWord] using ht
  | cons h ks =>
    cases h with
    | ordinary k => exact ⟨pre (6*k+1) (4*mixedWord ks t),by simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩
    | zeroTwo i j => exact ⟨pre (6*i+5) (4*pre (6*j+8) (4*mixedWord ks t)),by simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩

/-- Carry-prefix composition: a resolving rule valid with any merge frame
    can be lifted across an arbitrary mixed prefix without re-proving the
    recursive carry calculus. The right input is only required to be positive. -/
theorem mixedPrefixLift (ks : List CarryBlock) (t cost x : Nat)
    (ht : ∃ a,t=pre 1 a)
    (base : ∀ k l, nrun cost (d0 (frame k l) (pre 3 t)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x)))) (k l : Nat) :
    nrun (mixedCost ks+cost) (d0 (frame k l) (pre 3 (mixedWord ks t))) =
      some (d0 (push110 (2*k) l) (pre 7 (4*mixedOut ks x))) := by
  induction ks generalizing k l with
  | nil => simpa [mixedCost,mixedWord,mixedOut] using base k l
  | cons h ks ih =>
    let v := mixedWord ks t
    obtain ⟨a,ha⟩ : ∃ a,v=pre 1 a := mixedWord_positive_of ks t ht
    have hb : pre 4 a=pre 3 v := by rw [ha,←pre_add]
    cases h with
    | ordinary j =>
      simp only [mixedCost,mixedWord,mixedOut,←pre_add]
      rw [show 3+(6*j+2)=6*j+5 by omega]
      change nrun (34*j+72+mixedCost ks+cost)
        (d0 (frame k l) (pre (6*j+5) (4*v))) = _
      rw [ha,show 34*j+72+mixedCost ks+cost=(14*j+16)+((mixedCost ks+cost)+(56+20*j)) by omega,
        nrun_add,mergeRun,Option.bind_some,hb,nrun_add]
      have h := ih j (frame k l)
      change nrun (mixedCost ks+cost) (d0 (frame j (frame k l)) (pre 3 v)) = _ at h
      rw [h,Option.bind_some,unwindFrame]
    | zeroTwo i j =>
      simp only [mixedCost,mixedWord,mixedOut,←pre_add]
      rw [show 3+(6*i+6)=6*i+9 by omega]
      change nrun (34*i+34*j+178+mixedCost ks+cost)
        (d0 (frame k l) (pre (6*i+9) (4*pre (6*j+8) (4*v)))) = _
      rw [show 34*i+34*j+178+mixedCost ks+cost=(14*i+57)+((14*j+23)+((mixedCost ks+cost)+(20*j+20*i+98))) by omega,
        nrun_add,zeroScan,Option.bind_some,nrun_add,ha,evenMerge,Option.bind_some,hb,nrun_add]
      have h := ih j (push110 1 (4*push110 (2*i+3) (frame k l)+3))
      change nrun (mixedCost ks+cost) (d0 (frame j (push110 1 (4*push110 (2*i+3) (frame k l)+3))) (pre 3 v)) = _ at h
      rw [h,Option.bind_some,←push110_add,specialRestore]

theorem emptyLeftLift (ks : List CarryBlock) (t cost x : Nat)
    (ht : ∃ a,t=pre 1 a)
    (base : ∀ k l, nrun cost (d0 (frame k l) (pre 3 t)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x)))) :
    nrun (mixedCost ks+cost+16) (d0 0 (pre 5 (4*mixedWord ks t))) =
      some (d0 0 (pre 7 (4*mixedOut ks x))) := by
  let v := mixedWord ks t
  obtain ⟨a,ha⟩ : ∃ a,v=pre 1 a := mixedWord_positive_of ks t ht
  change nrun (mixedCost ks+cost+16) (d0 0 (pre 5 (4*v))) = _
  rw [ha,show mixedCost ks+cost+16=16+(mixedCost ks+cost) by omega,nrun_add]
  have h := mergeRun 0 0 a
  simp only [Nat.mul_zero,Nat.zero_add] at h
  rw [h,Option.bind_some]
  have hb : pre 4 a=pre 3 v := by rw [ha,←pre_add]
  rw [hb]
  have h' := mixedPrefixLift ks t cost x ht base 0 0
  simpa [v,push110] using h'

def zeroResolveWord (i : Nat) (zs : List Nat) (j b : Nat) : Nat :=
  pre (6*i+6) (4*zeroWord zs (pre (6*j+4) (4*b)))

def zeroResolveOut (i : Nat) (zs : List Nat) (j b : Nat) : Nat :=
  16*pairHalf i (specialHalf (zeroOut zs (pairHalf j b)))+15

theorem zeroChainBase (i j b k l : Nat) (zs : List Nat) :
    nrun (zeroCost zs+34*i+34*j+128)
      (d0 (frame k l) (pre 3 (zeroResolveWord i zs j b))) =
      some (d0 (push110 (2*k) l) (pre 7 (4*zeroResolveOut i zs j b))) := by
  unfold zeroResolveWord
  rw [←pre_add,show 3+(6*i+6)=6*i+9 by omega,
    show zeroCost zs+34*i+34*j+128=(zeroCost zs+34*i+34*j+114)+14 by omega,
    nrun_add,zeroChainResolve,Option.bind_some]
  unfold zeroResolveHalf
  rw [pairHalf_div4,show 2*(4*(16*pairHalf i (specialHalf (zeroOut zs (pairHalf j b)))+15))=8*zeroResolveOut i zs j b by unfold zeroResolveOut; omega]
  exact popFrame k l (zeroResolveOut i zs j b)

/-- The first previously uncovered zero-to-four family, now with arbitrary
    mixed carry prefix, arbitrary consecutive zero-residue scans, arbitrary
    run sizes, and an arbitrary untouched right suffix. -/
theorem emptyLeftZeroChainResolve (ks : List CarryBlock) (i : Nat) (zs : List Nat) (j b : Nat) :
    nrun (mixedCost ks+zeroCost zs+34*i+34*j+144)
      (d0 0 (pre 5 (4*mixedWord ks (zeroResolveWord i zs j b)))) =
      some (d0 0 (pre 7 (4*mixedOut ks (zeroResolveOut i zs j b)))) := by
  have ht : ∃ a, zeroResolveWord i zs j b=pre 1 a :=
    ⟨pre (6*i+5) (4*zeroWord zs (pre (6*j+4) (4*b))),by
      unfold zeroResolveWord; rw [←pre_add]; congr 1; omega⟩
  rw [show mixedCost ks+zeroCost zs+34*i+34*j+144=
    mixedCost ks+(zeroCost zs+34*i+34*j+128)+16 by omega]
  exact emptyLeftLift ks _ _ _ ht (fun k l => zeroChainBase i j b k l zs)

#print axioms zeroChainResolve
#print axioms mixedPrefixLift
#print axioms emptyLeftZeroChainResolve
end BB6.Agent14Holdout11
