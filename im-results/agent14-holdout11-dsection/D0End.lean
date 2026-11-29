import D0Carry
namespace BB6.Agent14Holdout11

/-- The special terminal excursion leaves one extra 110 frame. -/
theorem backTwo (n l b : Nat) :
    nrun 14 (d0 (push110 (n+2) l) (2*b)) =
      some (d0 (push110 n l) (pre 7 b)) := by
  have h := d0Back 2 (push110 n l) b
  have hL : push110 (n+2) l=pre 2 (2*pre 2 (2*push110 n l)) := by
    simp [push110,pre]; omega
  rw [hL]; exact h

theorem endZero (m l : Nat) :
    nrun (34*m+77) (d0 l (pre (6*m+9) 0)) =
      some (d0 (4*push110 1 l+3) (8*push111100 m 15)) := by
  rw [show 6*m+9=3*(2*m+3) by omega,
    show 34*m+77=7*(2*m+3)+(14+(42+20*m)) by omega,
    nrun_add,triplePump,Option.bind_some,nrun_add,
    show 2*m+3=(2*m+1)+2 by omega]
  have h := backTwo (2*m+1) l 0
  simp only [Nat.mul_zero] at h
  rw [h,Option.bind_some,nrun_add]
  have g := sweepRestore 0 (push110 (2*m+1) l) 0
  simp only [Nat.mul_zero,Nat.zero_add,push111100] at g
  rw [g,Option.bind_some,push110_add,restorePump]

theorem endTwo (m l : Nat) :
    nrun (34*m+111) (d0 l (pre (6*m+5) 0)) =
      some (d0 (4*push110 1 l+3) (8*push111100 m 15)) := by
  rw [show 6*m+5=3*(2*m+1)+2 by omega,pre_add,
    show 34*m+111=7*(2*m+1)+(5+(8+(14+(21+(14+(42+20*m)))))) by omega,
    nrun_add,triplePump,Option.bind_some,nrun_add]
  have h := d0Gap (push110 (2*m+1) l) 0
  simp only [Nat.mul_zero,Nat.zero_add] at h
  rw [show pre 2 0=3 by decide,h,Option.bind_some,nrun_add]
  have g := d0Odd 0 (2*push110 (2*m+1) l) 0
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at g
  have hL : pre 3 (2*(2*push110 (2*m+1) l))=32*push110 (2*m+1) l+7 := by simp [pre]; omega
  rw [hL] at g
  rw [g,Option.bind_some,nrun_add,
    show 4*(2*push110 (2*m+1) l)+3=push110 (2*m+2) l by
      have hh : push110 ((2*m+1)+1) l=8*push110 (2*m+1) l+3 := rfl
      rw [show 2*m+1+1=2*m+2 by omega] at hh
      omega]
  have h' := backTwo (2*m) l 3
  rw [show pre 7 3=pre 9 0 by decide] at h'
  rw [h',Option.bind_some,nrun_add]
  have p := triplePump 3 (push110 (2*m) l) 0
  rw [p,Option.bind_some,nrun_add,←push110_add,
    show 3+2*m=(2*m+1)+2 by omega]
  have p' := backTwo (2*m+1) l 0
  simp only [Nat.mul_zero] at p'
  rw [p',Option.bind_some,nrun_add]
  have s := sweepRestore 0 (push110 (2*m+1) l) 0
  simp only [Nat.mul_zero,Nat.zero_add,push111100] at s
  rw [s,Option.bind_some,push110_add,restorePump]

def flushOut : Nat → Nat → Nat
  | 0,b => 16*b+15
  | k+1,b => 4*push111100 k (256*b+255)

/-- Unwind one odd merge frame in the terminal left phase. -/
theorem flushFrame (k l b : Nat) :
    nrun (18+20*k) (d0 (4*push110 1 (frame k l)+3) (2*b)) =
      some (d0 (4*push110 1 l+3) (2*flushOut k b)) := by
  rw [show 18+20*k=10+(8+20*k) by omega,nrun_add]
  have h := d0Even 0 (frame k l) b
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at h
  have hL : 4*push110 1 (frame k l)+3=pre 4 (2*frame k l) := by simp [pre,push110]; omega
  rw [hL,h,Option.bind_some,nrun_add]
  have g := d0Odd 0 (push110 (2*k+1) l) (4*b+3)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at g
  have hL' : 8*frame k l+7=pre 3 (2*push110 (2*k+1) l) := by simp [pre,frame]; omega
  rw [hL',g,Option.bind_some,show 4*(4*b+3)+3=16*b+15 by omega]
  cases k with
  | zero => simp [flushOut,nrun]
  | succ k =>
    rw [show 20*(k+1)=20+20*k by omega,nrun_add,
      show 2*(k+1)+1=2+(2*k+1) by omega,push110_add,restorePair,Option.bind_some,
      show 16*(16*b+15)+15=256*b+255 by omega,push110_add,restorePump]
    simp [flushOut,←Nat.mul_assoc]

/-- Finish the empty-left terminal excursion. -/
theorem finishEnd (b : Nat) :
    nrun 30 (d0 (4*push110 1 0+3) (2*b)) = some (d0 0 (pre 9 b)) := by
  rw [show (30:Nat)=10+(8+12) by decide,nrun_add]
  have h := d0Even 0 0 b
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at h
  have hL : 4*push110 1 0+3=pre 4 (2*0) := by decide
  rw [hL,h,Option.bind_some,nrun_add]
  have g := d0Odd 0 0 (4*b+3)
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at g
  rw [show pre 3 (2*0)=7 by decide] at g
  rw [g,Option.bind_some]
  have s := d0Back 0 0 (16*b+15)
  have hb : pre 4 b=16*b+15 := by simp [pre]; omega
  rw [←hb,←pre_add] at s
  rw [show 4*(4*b+3)+3=pre 4 b by rw [hb]; omega]
  simpa [pre] using s

def endCarryCost : List Nat → Nat
  | [] => 0
  | k::ks => 34*k+34+endCarryCost ks

def endCarryOut : List Nat → Nat → Nat
  | [], b => b
  | k::ks, b => flushOut k (endCarryOut ks b)

/-- Both terminal residues share an identical flush; only the cost differs. -/
theorem endCarryFrom (ks : List Nat) (k l m : Nat) (z : Bool) :
    nrun (endCarryCost ks+34*m+(if z then 111 else 77)+18+20*k)
      (d0 (frame k l) (pre 3 (carryWord ks (pre (6*m+(if z then 2 else 6)) 0)))) =
      some (d0 (4*push110 1 l+3)
        (2*flushOut k (endCarryOut ks (4*push111100 m 15)))) := by
  induction ks generalizing k l with
  | nil =>
    simp only [endCarryCost,carryWord,endCarryOut,Nat.zero_add,←pre_add]
    cases z <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · rw [show 3+(6*m+6)=6*m+9 by omega,
        show 34*m+77+18+20*k=(34*m+77)+(18+20*k) by omega,
        nrun_add,endZero,Option.bind_some,show 8*push111100 m 15=2*(4*push111100 m 15) by omega,flushFrame]
    · rw [show 3+(6*m+2)=6*m+5 by omega,
        show 34*m+111+18+20*k=(34*m+111)+(18+20*k) by omega,
        nrun_add,endTwo,Option.bind_some,show 8*push111100 m 15=2*(4*push111100 m 15) by omega,flushFrame]
  | cons j js ih =>
    simp only [endCarryCost,carryWord,endCarryOut,←pre_add]
    rw [show 3+(6*j+2)=6*j+5 by omega]
    let t := carryWord js (pre (6*m+(if z then 2 else 6)) 0)
    have ht : ∃ a, t=pre 1 a := by
      cases js with
      | nil =>
        exact ⟨pre (6*m+(if z then 2 else 6)-1) 0,by dsimp [t,carryWord]; rw [←pre_add]; congr 1; cases z <;> simp <;> omega⟩
      | cons u us =>
        exact ⟨pre (6*u+1) (4*carryWord us (pre (6*m+(if z then 2 else 6)) 0)),by dsimp [t,carryWord]; rw [←pre_add]; congr 1; omega⟩
    obtain ⟨a,ha⟩ := ht
    change nrun (34*j+34+endCarryCost js+34*m+(if z then 111 else 77)+18+20*k)
      (d0 (frame k l) (pre (6*j+5) (4*t))) = _
    rw [ha,show 34*j+34+endCarryCost js+34*m+(if z then 111 else 77)+18+20*k=
      (14*j+16)+((endCarryCost js+34*m+(if z then 111 else 77)+18+20*j)+(18+20*k)) by omega,
      nrun_add,mergeRun,Option.bind_some]
    have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
    rw [hb,nrun_add]
    have h := ih j (frame k l)
    change nrun (endCarryCost js+34*m+(if z then 111 else 77)+18+20*j)
      (d0 (frame j (frame k l)) (pre 3 t)) = _ at h
    rw [h,Option.bind_some,flushFrame]

/-- Empty-left carry chain terminated by an all-zero tail. z distinguishes
    terminal run 2 mod 6 from 0 mod 6. -/
theorem emptyLeftEndCarry (ks : List Nat) (m : Nat) (z : Bool) :
    nrun (endCarryCost ks+34*m+(if z then 175 else 141))
      (d0 0 (pre 5 (4*carryWord ks (pre (6*m+(if z then 2 else 6)) 0)))) =
      some (d0 0 (pre 13 (endCarryOut ks (4*push111100 m 15)))) := by
  let t := carryWord ks (pre (6*m+(if z then 2 else 6)) 0)
  have ht : ∃ a, t=pre 1 a := by
    cases ks with
    | nil =>
      exact ⟨pre (6*m+(if z then 2 else 6)-1) 0,by dsimp [t,carryWord]; rw [←pre_add]; congr 1; cases z <;> simp <;> omega⟩
    | cons u us =>
      exact ⟨pre (6*u+1) (4*carryWord us (pre (6*m+(if z then 2 else 6)) 0)),by dsimp [t,carryWord]; rw [←pre_add]; congr 1; omega⟩
  obtain ⟨a,ha⟩ := ht
  change nrun (endCarryCost ks+34*m+(if z then 175 else 141)) (d0 0 (pre 5 (4*t))) = _
  rw [ha,show endCarryCost ks+34*m+(if z then 175 else 141)=
    16+((endCarryCost ks+34*m+(if z then 111 else 77)+18)+30) by cases z <;> simp <;> omega,nrun_add]
  have h := mergeRun 0 0 a
  simp only [Nat.mul_zero,Nat.zero_add] at h
  rw [h,Option.bind_some]
  have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
  rw [hb,nrun_add]
  have h' := endCarryFrom ks 0 0 m z
  simp only [Nat.mul_zero,Nat.add_zero] at h'
  change nrun (endCarryCost ks+34*m+(if z then 111 else 77)+18) (d0 (frame 0 0) (pre 3 t)) = _ at h'
  rw [h',Option.bind_some,finishEnd,flushOut]
  have hf (b : Nat) : 16*b+15=pre 4 b := by simp [pre]; omega
  rw [hf,←pre_add]

#print axioms emptyLeftEndCarry
#print axioms endZero
#print axioms endTwo
#print axioms flushFrame
#print axioms finishEnd
end BB6.Agent14Holdout11
