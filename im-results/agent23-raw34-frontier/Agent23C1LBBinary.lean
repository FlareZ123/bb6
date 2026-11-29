import Agent23C1LBNestedA

namespace BB6.Agent23C1LBBinary
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def p (b : Bool) : PartialMachine := table [21,18,22,14,11,15,16,23,if b then 19 else 7,4,3,0]
def U : List Bool := [true,true,true,true]
def V : List Bool := [true,true,true,false]
def W : List Bool := [false,true,true,true]
def cfg (R : List Bool) : Z0 := ⟨3,[false,false,true],R⟩

theorem rot (k : Nat) (R : List Bool) :
    [true,true,true] ++ rep W k ++ [true] ++ R = rep V k ++ U ++ R := by
  have h := BB6.Agent23C1LBNestedA.rotateWord [true,true,true] [false] k
  change [true,true,true] ++ rep W k = rep V k ++ [true,true,true] at h
  rw [h]
  simp only [List.append_assoc]
  rfl

/-- One exact little-endian increment, preserving an arbitrary suffix. -/
theorem increment (b : Bool) (k : Nat) (R : List Bool) :
    run0 (p b) (8*k+12) (cfg (rep U k ++ V ++ R)) =
      some (cfg (rep V k ++ U ++ R)) := by
  have h1 : run0 (p b) 2 (cfg (rep U k ++ V ++ R)) =
      some ⟨3,[true,false,true],rep U k ++ V ++ R⟩ := by cases b <;> rfl
  have h2 := sweepR (p b) 3 [true] [] U U 4
    (by intro L R; cases b <;> rfl) k [false,true] (V ++ R)
  have h3 : run0 (p b) 5 ⟨3,[true] ++ rep U k ++ [false,true],V ++ R⟩ =
      some ⟨2,U ++ rep U k ++ [false,true],[true] ++ R⟩ := by cases b <;> rfl
  have h4 := sweepL (p b) 2 U [] U W 4
    (by intro L R; cases b <;> rfl) k [false,true] ([true] ++ R)
  have h5 : run0 (p b) 5 ⟨2,U ++ [false,true],rep W k ++ [true] ++ R⟩ =
      some (cfg ([true,true,true] ++ rep W k ++ [true] ++ R)) := by cases b <;> rfl
  simp only [List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 2+4*k+5+4*k+5=8*k+12 by omega] at H
  rw [← List.append_assoc (rep W k) [true] R, ← List.append_assoc [true,true,true] (rep W k ++ [true]) R, ← List.append_assoc [true,true,true] (rep W k) [true], rot] at H
  simpa only [List.append_assoc] using H

/-- First n binary blocks run through all their values, without touching the suffix. -/
def cost : Nat → Nat
  | 0 => 0
  | n+1 => cost n + (8*n+12) + cost n

theorem drain (b : Bool) (n : Nat) (R : List Bool) :
    run0 (p b) (cost n) (cfg (rep V n ++ R)) = some (cfg (rep U n ++ R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (V ++ R)
    have h2 := increment b n R
    have h3 := ih (U ++ R)
    simp only [List.append_assoc] at h1 h2 h3
    have H := join0 (join0 h1 h2) h3
    rw [← List.append_assoc (rep V n) V R, rep_snoc V n,
      ← List.append_assoc (rep U n) U R, rep_snoc U n] at H
    simpa only [cost,rep] using H

def carryCost (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (8*j+12) + cost j + carryCost (j+1) k

theorem carryDrain (b : Bool) (j k : Nat) (R : List Bool) :
    run0 (p b) (carryCost j k) (cfg (rep U j ++ rep V k ++ R)) =
      some (cfg (rep U (j+k) ++ R)) := by
  induction k generalizing j with
  | zero => simp [carryCost,rep,run0]
  | succ k ih =>
    have h1 := increment b j (rep V k ++ R)
    have h2 := drain b j (U ++ rep V k ++ R)
    have h3 := ih (j+1)
    simp only [List.append_assoc] at h1 h2
    have h12 := join0 h1 h2
    rw [← List.append_assoc (rep U j) U, rep_snoc U j] at h12
    have h12' : run0 (p b) (8*j+12+cost j) (cfg (rep U j ++ V ++ rep V k ++ R)) = some (cfg (rep U (j+1) ++ rep V k ++ R)) := by
      simpa only [rep,List.append_assoc] using h12
    have H := join0 h12' h3
    simpa only [carryCost,rep,List.append_assoc,show j+1+k=j+(k+1) by omega] using H

/-- The all-ones word is extended by one block, returning to all zero blocks except the last. -/
theorem outer0 (k : Nat) :
    run0 (p false) (8*k+13) (cfg (rep U k)) =
      some (cfg (rep V k ++ U)) := by
  have h1 : run0 (p false) 2 (cfg (rep U k)) = some ⟨3,[true,false,true],rep U k⟩ := by rfl
  have h2 := sweepR (p false) 3 [true] [] U U 4
    (by intro L R; rfl) k [false,true] []
  have h3 : run0 (p false) 2 ⟨3,[true] ++ rep U k ++ [false,true],[]⟩ =
      some ⟨2,[true] ++ rep U k ++ [false,true],[true]⟩ := by rfl
  have h4 := sweepL (p false) 2 [true] [] U W 4
    (by intro L R; rfl) k [false,true] [true]
  have h5 : run0 (p false) 9 ⟨2,[true,false,true],rep W k ++ [true]⟩ =
      some (cfg ([true,true,true] ++ rep W k ++ [true])) := by rfl
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 2+4*k+2+4*k+9=8*k+13 by omega] at H
  have ht := rot k []
  simp only [List.append_nil,List.append_assoc] at ht
  rw [ht] at H
  exact H

theorem outer1 (k : Nat) :
    run0 (p true) (8*(k+1)+23) (cfg (rep U (k+1))) =
      some (cfg (U ++ rep V k ++ U)) := by
  have h1 : run0 (p true) 2 (cfg (rep U (k+1))) = some ⟨3,[true,false,true],rep U (k+1)⟩ := by rfl
  have h2 := sweepR (p true) 3 [true] [] U U 4
    (by intro L R; rfl) (k+1) [false,true] []
  have h3 : run0 (p true) 2 ⟨3,[true] ++ rep U (k+1) ++ [false,true],[]⟩ =
      some ⟨2,[true] ++ rep U (k+1) ++ [false,true],[true]⟩ := by rfl
  have h4 := sweepL (p true) 2 [true] [] U W 4
    (by intro L R; rfl) (k+1) [false,true] [true]
  have h5 : run0 (p true) 9 ⟨2,[true,false,true],rep W (k+1) ++ [true]⟩ =
      some ⟨3,[true,false,true],[true,true,true] ++ rep W (k+1) ++ [true]⟩ := by rfl
  have h6 : run0 (p true) 10 ⟨3,[true,false,true],[true,true,true] ++ rep W (k+1) ++ [true]⟩ =
      some (cfg (U ++ [true,true,true] ++ rep W k ++ [true])) := by rfl
  simp only [List.nil_append,List.append_nil,List.append_assoc] at h1 h2 h3 h4 h5 h6
  have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  rw [show 2+4*(k+1)+2+4*(k+1)+9+10=8*(k+1)+23 by omega] at H
  have ht := rot k []
  simp only [List.append_nil,List.append_assoc] at ht
  rw [ht] at H
  simpa only [List.append_assoc] using H

def family (n : Nat) : Z0 := cfg (rep U (n+2))
def growthCost (b : Bool) (n : Nat) : Nat :=
  if b then 8*(n+2)+23+carryCost 1 (n+1) else 8*(n+2)+13+cost (n+2)

theorem growth (b : Bool) (n : Nat) : run0 (p b) (growthCost b n) (family n) = some (family (n+1)) := by
  cases b with
  | false =>
    have H := join0 (outer0 (n+2)) (drain false (n+2) U)
    rw [rep_snoc] at H
    simpa only [growthCost,Bool.false_eq_true,ite_false,family,rep,show n+2+1=n+1+2 by omega] using H
  | true =>
    have h1 := outer1 (n+1)
    have h2 := carryDrain true 1 (n+1) U
    rw [show 1+(n+1)=n+2 by omega,rep_snoc U (n+2)] at h2
    have H := join0 h1 (by simpa only [rep,List.append_nil,List.append_assoc] using h2)
    simpa only [growthCost,ite_true,family,rep,show n+1+1=n+2 by omega,show n+2+1=n+1+2 by omega] using H

theorem never (b : Bool) (m : Machine) (hm : compatible (p b) m) : NeverHalts m :=
  never_of_growth (p b) family (if b then 47 else 49) (growthCost b)
    (by cases b <;> decide +kernel) (by intro n; cases b <;> simp [growthCost] <;> omega)
    (growth b) m hm

#print axioms never
end BB6.Agent23C1LBBinary
