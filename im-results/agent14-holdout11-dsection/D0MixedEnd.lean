import D0Mixed
set_option maxRecDepth 256
set_option maxHeartbeats 300000
namespace BB6.Agent14Holdout11

def specialEndCore (y : Nat) : Nat := 16*(16*(16*y+15)+3)+3

private theorem eightAsTwo (x : Nat) : 8*x=2*(4*x) := by omega
private theorem evenOddRight (x : Nat) : 2*(4*(4*(4*x)+3))=8*(16*x+3) := by omega
private theorem leftAfterEven (n f : Nat) : 8*push110 (n+1) f+7=pre 5 (2*push110 n f) := by
  simp only [push110,pre]
  omega
private theorem specialEndCore_expanded (y : Nat) : specialEndCore y=4096*y+3891 := by
  unfold specialEndCore
  omega

/-- Output of an entire zero/two frame after the inner odd merge has
    been flushed in the terminal left phase. -/
def specialEndOut (m j b : Nat) : Nat :=
  4*push111100 m (specialEndCore (flushOut j b))

/-- The zero/two frame can be flushed directly at the blank-tail end.
    The right suffix is arbitrary; the result leaves the same ordinary
    frame shape as `flushFrame`. -/
theorem flushSpecial (m k l y : Nat) :
    nrun (60+20*m+20*k)
      (d0 (4*push110 2 (4*push110 (2*m+3) (frame k l)+3)+3) (2*y)) =
      some (d0 (4*push110 1 l+3)
        (2*flushOut k (4*push111100 m (specialEndCore y)))) := by
  let f := frame k l
  let p := push110 (2*m+2) f
  let q := push110 (2*m+1) f
  let x := 16*y+15
  let u := 16*x+3
  let v := 16*u+3
  rw [show 60+20*m+20*k=20+(12+(10+(20*m+(18+20*k)))) by omega,
    nrun_add,restorePair,Option.bind_some,nrun_add]
  have hL : 4*(4*push110 (2*m+3) f+3)+3 = pre 6 (2*p) := by
    dsimp [p]
    simp only [push110,pre]
    omega
  change (nrun 12 (d0 (4*(4*push110 (2*m+3) f+3)+3) (8*x))).bind _ = _
  rw [hL,eightAsTwo x]
  have h := d0Even 1 p (4*x)
  simp only [Nat.reducePow] at h
  have hr : 2*(4*(4*(4*x)+3))=8*u := evenOddRight x
  rw [hr] at h
  rw [h,Option.bind_some,nrun_add]
  have hL' : 8*p+7=pre 5 (2*q) := leftAfterEven (2*m+1) f
  rw [hL',eightAsTwo u]
  have g := d0Odd 1 q (4*u)
  simp only [Nat.reducePow] at g
  have hr' : 2*(4*(4*(4*u)+3))=8*v := evenOddRight u
  rw [hr'] at g
  rw [g,Option.bind_some,nrun_add]
  have hq : q=push110 (2*m) (push110 1 f) := by dsimp [q]; rw [push110_add]
  rw [hq,restorePump,Option.bind_some,eightAsTwo (push111100 m v)]
  change nrun (18+20*k) (d0 (4*push110 1 (frame k l)+3) (2*(4*push111100 m v))) = _
  rw [flushFrame]
  rfl

def mixedEndCost : List CarryBlock → Nat
  | [] => 0
  | .ordinary k::ks => 34*k+34+mixedEndCost ks
  | .zeroTwo m j::ks => 34*m+34*j+140+mixedEndCost ks

def mixedEndOut : List CarryBlock → Nat → Nat
  | [], b => b
  | .ordinary k::ks, b => flushOut k (mixedEndOut ks b)
  | .zeroTwo m j::ks, b => specialEndOut m j (mixedEndOut ks b)

def mixedEndTail (m : Nat) (z : Bool) : Nat := pre (6*m+(if z then 2 else 6)) 0

theorem mixedEnd_positive (ks : List CarryBlock) (m : Nat) (z : Bool) :
    ∃ a, mixedWord ks (mixedEndTail m z)=pre 1 a := by
  cases ks with
  | nil =>
    exact ⟨pre (6*m+(if z then 2 else 6)-1) 0,by
      simp only [mixedWord,mixedEndTail]; rw [←pre_add]; congr 1; cases z <;> simp <;> omega⟩
  | cons h ks =>
    cases h with
    | ordinary k =>
      exact ⟨pre (6*k+1) (4*mixedWord ks (mixedEndTail m z)),by
        simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩
    | zeroTwo i j =>
      exact ⟨pre (6*i+5) (4*pre (6*j+8) (4*mixedWord ks (mixedEndTail m z))),by
        simp only [mixedWord]; rw [←pre_add]; congr 1; omega⟩

/-- A mixed chain of arbitrary length with either terminal residue. -/
theorem mixedEndFrom (ks : List CarryBlock) (k l m : Nat) (z : Bool) :
    nrun (mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*k)
      (d0 (frame k l) (pre 3 (mixedWord ks (mixedEndTail m z)))) =
      some (d0 (4*push110 1 l+3)
        (2*flushOut k (mixedEndOut ks (4*push111100 m 15)))) := by
  induction ks generalizing k l with
  | nil =>
    simp only [mixedEndCost,mixedWord,mixedEndOut,mixedEndTail,Nat.zero_add,←pre_add]
    cases z <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · rw [show 3+(6*m+6)=6*m+9 by omega,
        show 34*m+77+18+20*k=(34*m+77)+(18+20*k) by omega,
        nrun_add,endZero,Option.bind_some,show 8*push111100 m 15=2*(4*push111100 m 15) by omega,flushFrame]
    · rw [show 3+(6*m+2)=6*m+5 by omega,
        show 34*m+111+18+20*k=(34*m+111)+(18+20*k) by omega,
        nrun_add,endTwo,Option.bind_some,show 8*push111100 m 15=2*(4*push111100 m 15) by omega,flushFrame]
  | cons h ks ih =>
    let t := mixedWord ks (mixedEndTail m z)
    obtain ⟨a,ha⟩ : ∃ a,t=pre 1 a := mixedEnd_positive ks m z
    have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
    cases h with
    | ordinary j =>
      simp only [mixedEndCost,mixedWord,mixedEndOut,←pre_add]
      rw [show 3+(6*j+2)=6*j+5 by omega]
      change nrun (34*j+34+mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*k)
        (d0 (frame k l) (pre (6*j+5) (4*t))) = _
      rw [ha,show 34*j+34+mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*k=
        (14*j+16)+((mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*j)+(18+20*k)) by omega,
        nrun_add,mergeRun,Option.bind_some,hb,nrun_add]
      have h := ih j (frame k l)
      change nrun (mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*j)
        (d0 (frame j (frame k l)) (pre 3 t)) = _ at h
      rw [h,Option.bind_some,flushFrame]
    | zeroTwo i j =>
      simp only [mixedEndCost,mixedWord,mixedEndOut,←pre_add]
      rw [show 3+(6*i+6)=6*i+9 by omega]
      change nrun (34*i+34*j+140+mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*k)
        (d0 (frame k l) (pre (6*i+9) (4*pre (6*j+8) (4*t)))) = _
      rw [show 34*i+34*j+140+mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*k=
        (14*i+57)+((14*j+23)+((mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*j)+(60+20*i+20*k))) by omega,
        nrun_add,zeroScan,Option.bind_some,nrun_add,ha,evenMerge,Option.bind_some,hb,nrun_add]
      have h := ih j (push110 1 (4*push110 (2*i+3) (frame k l)+3))
      change nrun (mixedEndCost ks+34*m+(if z then 111 else 77)+18+20*j)
        (d0 (frame j (push110 1 (4*push110 (2*i+3) (frame k l)+3))) (pre 3 t)) = _ at h
      rw [h,Option.bind_some,←push110_add,flushSpecial]
      rfl

/-- The mixed terminal return at the actual empty-left section. -/
theorem emptyLeftMixedEnd (ks : List CarryBlock) (m : Nat) (z : Bool) :
    nrun (mixedEndCost ks+34*m+(if z then 175 else 141))
      (d0 0 (pre 5 (4*mixedWord ks (mixedEndTail m z)))) =
      some (d0 0 (pre 13 (mixedEndOut ks (4*push111100 m 15)))) := by
  let t := mixedWord ks (mixedEndTail m z)
  obtain ⟨a,ha⟩ : ∃ a,t=pre 1 a := mixedEnd_positive ks m z
  change nrun (mixedEndCost ks+34*m+(if z then 175 else 141)) (d0 0 (pre 5 (4*t))) = _
  rw [ha,show mixedEndCost ks+34*m+(if z then 175 else 141)=
    16+((mixedEndCost ks+34*m+(if z then 111 else 77)+18)+30) by cases z <;> simp <;> omega,nrun_add]
  have h := mergeRun 0 0 a
  simp only [Nat.mul_zero,Nat.zero_add] at h
  rw [h,Option.bind_some]
  have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
  rw [hb,nrun_add]
  have h' := mixedEndFrom ks 0 0 m z
  simp only [Nat.mul_zero,Nat.add_zero] at h'
  change nrun (mixedEndCost ks+34*m+(if z then 111 else 77)+18) (d0 (frame 0 0) (pre 3 t)) = _ at h'
  rw [h',Option.bind_some,finishEnd,flushOut]
  have hf (b : Nat) : 16*b+15=pre 4 b := by simp [pre]; omega
  rw [hf,←pre_add]

#print axioms flushSpecial
#print axioms mixedEndFrom
#print axioms emptyLeftMixedEnd
end BB6.Agent14Holdout11
