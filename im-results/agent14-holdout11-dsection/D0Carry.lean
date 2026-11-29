import D0Block
namespace BB6.Agent14Holdout11

/-- A rightward merge leaves a zero followed by an odd number of 110 frames. -/
def frame (k l : Nat) : Nat := 2*push110 (2*k+1) l

def carryWord : List Nat → Nat → Nat
  | [], t => t
  | k::ks, t => pre (6*k+2) (4*carryWord ks t)

def carryOut : List Nat → Nat → Nat
  | [], x => x
  | k::ks, x => push111100 k (16*carryOut ks x+15)

def carryCost : List Nat → Nat
  | [] => 0
  | k::ks => 34*k+72+carryCost ks

/-- Merge a right run of length 5 mod 6 into the next positive run. -/
theorem mergeRun (k l b : Nat) :
    nrun (14*k+16) (d0 l (pre (6*k+5) (4*pre 1 b))) =
      some (d0 (frame k l) (pre 4 b)) := by
  rw [show 6*k+5=3*(2*k+1)+2 by omega,pre_add,
    show 14*k+16=7*(2*k+1)+9 by omega,nrun_add,triplePump,Option.bind_some]
  have h : pre 2 (4*pre 1 b)=32*b+19 := by simp [pre]; omega
  rw [h,d0Merge]
  have h' : pre 4 b=16*b+15 := by simp [pre]; omega
  rw [h',frame]

/-- Pop a merge frame at the end of a leftward restoration. -/
theorem popFrame (k l x : Nat) :
    nrun 14 (d0 (4*frame k l+3) (8*x)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x))) := by
  have h := d0Back 2 (push110 (2*k) l) (4*x)
  have hL : 4*frame k l+3=pre 2 (2*pre 2 (2*push110 (2*k) l)) := by
    simp [frame,push110,pre]; omega
  rw [hL,show 8*x=2*(4*x) by omega]
  exact h

/-- Unwind the residual even 110 frames, then pop the next merge frame. -/
theorem unwindFrame (j k l x : Nat) :
    nrun (56+20*j) (d0 (push110 (2*j) (frame k l)) (pre 7 (4*x))) =
      some (d0 (push110 (2*k) l) (pre 7 (4*push111100 j (16*x+15)))) := by
  rw [show 56+20*j=42+(20*j+14) by omega,nrun_add]
  have h := sweepRestore 0 (push110 (2*j) (frame k l)) x
  simp only [Nat.mul_zero,Nat.zero_add,push111100] at h
  rw [h,Option.bind_some,nrun_add,restorePump,Option.bind_some,popFrame]

/-- A chain of arbitrary many 2 mod 6 runs, followed by a 4 mod 6 run,
    can be processed with all intervening gaps equal to two. The theorem
    retains an arbitrary left continuation and arbitrary right tail. -/
theorem carryFrom (ks : List Nat) (k l m b : Nat) :
    nrun (carryCost ks+34*m+56)
      (d0 (frame k l) (pre 3 (carryWord ks (pre (6*m+4) (4*b))))) =
      some (d0 (push110 (2*k) l)
        (pre 7 (4*carryOut ks (push111100 m (16*b+15))))) := by
  induction ks generalizing k l with
  | nil =>
    simp only [carryCost,carryWord,carryOut,Nat.zero_add,←pre_add]
    rw [show 3+(6*m+4)=6*m+7 by omega,show 34*m+56=(34*m+42)+14 by omega,
      nrun_add,sweepRestore,Option.bind_some,popFrame]
  | cons j js ih =>
    simp only [carryCost,carryWord,carryOut,←pre_add]
    rw [show 3+(6*j+2)=6*j+5 by omega]
    let t := carryWord js (pre (6*m+4) (4*b))
    have ht : ∃ a, t=pre 1 a := by
      cases js with
      | nil =>
        exact ⟨pre (6*m+3) (4*b),by dsimp [t,carryWord]; rw [←pre_add]; congr 1; omega⟩
      | cons u us =>
        exact ⟨pre (6*u+1) (4*carryWord us (pre (6*m+4) (4*b))),by dsimp [t,carryWord]; rw [←pre_add]; congr 1; omega⟩
    obtain ⟨a,ha⟩ := ht
    change nrun (34*j+72+carryCost js+34*m+56)
      (d0 (frame k l) (pre (6*j+5) (4*t))) = _
    rw [ha,show 34*j+72+carryCost js+34*m+56=(14*j+16)+((carryCost js+34*m+56)+(56+20*j)) by omega,
      nrun_add,mergeRun,Option.bind_some]
    have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
    rw [hb,nrun_add]
    have h := ih j (frame k l)
    change nrun (carryCost js+34*m+56) (d0 (frame j (frame k l)) (pre 3 t)) = _ at h
    rw [h,Option.bind_some,unwindFrame]

/-- Blank-left carry return: unbounded number and size of carry blocks.
    The initial 5/00 run supplies the bottom merge frame. -/
theorem emptyLeftCarry (ks : List Nat) (m b : Nat) :
    nrun (carryCost ks+34*m+72)
      (d0 0 (pre 5 (4*carryWord ks (pre (6*m+4) (4*b))))) =
      some (d0 0 (pre 7 (4*carryOut ks (push111100 m (16*b+15))))) := by
  let t := carryWord ks (pre (6*m+4) (4*b))
  have ht : ∃ a, t=pre 1 a := by
    cases ks with
    | nil =>
      exact ⟨pre (6*m+3) (4*b),by dsimp [t,carryWord]; rw [←pre_add]; congr 1; omega⟩
    | cons u us =>
      exact ⟨pre (6*u+1) (4*carryWord us (pre (6*m+4) (4*b))),by dsimp [t,carryWord]; rw [←pre_add]; congr 1; omega⟩
  obtain ⟨a,ha⟩ := ht
  change nrun (carryCost ks+34*m+72) (d0 0 (pre 5 (4*t))) = _
  rw [ha,show carryCost ks+34*m+72=16+(carryCost ks+34*m+56) by omega,nrun_add]
  have h := mergeRun 0 0 a
  simp only [Nat.mul_zero,Nat.zero_add] at h
  rw [h,Option.bind_some]
  have hb : pre 4 a=pre 3 t := by rw [ha,←pre_add]
  rw [hb]
  have h' := carryFrom ks 0 0 m b
  simpa [t,push110] using h'

#print axioms emptyLeftCarry
end BB6.Agent14Holdout11
