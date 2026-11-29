import Agent23C1LBBinary
namespace BB6.Agent23C1LBBinary2
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
open BB6.Agent23C1LBBinary (U V W rot)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
inductive Variant where | a | b | c | d

def p : Variant → PartialMachine
  | .a => table [21,0,22,6,11,15,16,23,2,13,19,4]
  | .b => table [21,0,22,18,11,15,16,23,2,19,6,4]
  | .c => table [21,0,22,18,11,15,16,23,7,19,20,4]
  | .d => table [21,2,22,18,11,15,16,23,20,19,0,4]
def sCost : Variant → Nat | .a => 6 | _ => 4
def tCost : Variant → Nat | .a => 7 | _ => 5
def incCost (v : Variant) (k : Nat) : Nat := 2+4*k+5+sCost v*k+tCost v
def cfg (L R : List Bool) : Z0 := ⟨3,[false,false]++L,R⟩

theorem increment (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (p v) (incCost v k) (cfg L (rep U k ++ V ++ R)) =
      some (cfg L (rep V k ++ U ++ R)) := by
  have h1 : run0 (p v) 2 (cfg L (rep U k ++ V ++ R)) =
      some ⟨3,[true,false]++L,rep U k ++ V ++ R⟩ := by cases v <;> rfl
  have h2 := sweepR (p v) 3 [true] [] U U 4
    (by intro L R; cases v <;> rfl) k ([false]++L) (V ++ R)
  have h3 : run0 (p v) 5 ⟨3,[true] ++ rep U k ++ [false]++L,V ++ R⟩ =
      some ⟨2,U ++ rep U k ++ [false]++L,[true] ++ R⟩ := by cases v <;> rfl
  have h4 := sweepL (p v) 2 U [] U W (sCost v)
    (by intro L R; cases v <;> rfl) k ([false]++L) ([true] ++ R)
  have h5 : run0 (p v) (tCost v) ⟨2,U ++ [false]++L,rep W k ++ [true] ++ R⟩ =
      some (cfg L ([true,true,true] ++ rep W k ++ [true] ++ R)) := by cases v <;> rfl
  simp only [List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [← List.append_assoc (rep W k) [true] R, ← List.append_assoc [true,true,true] (rep W k ++ [true]) R, ← List.append_assoc [true,true,true] (rep W k) [true], rot] at H
  simpa only [incCost,List.append_assoc] using H

def cost (v : Variant) : Nat → Nat
  | 0 => 0
  | n+1 => cost v n + incCost v n + cost v n

theorem drain (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (p v) (cost v n) (cfg L (rep V n ++ R)) = some (cfg L (rep U n ++ R)) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (V ++ R)
    have h2 := increment v n L R
    have h3 := ih (U ++ R)
    simp only [List.append_assoc] at h1 h2 h3
    have H := join0 (join0 h1 h2) h3
    rw [← List.append_assoc (rep V n) V R, rep_snoc V n,
      ← List.append_assoc (rep U n) U R, rep_snoc U n] at H
    simpa only [cost,rep] using H

def carryCost (v : Variant) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => incCost v j + cost v j + carryCost v (j+1) k

theorem carryDrain (v : Variant) (j k : Nat) (L R : List Bool) :
    run0 (p v) (carryCost v j k) (cfg L (rep U j ++ rep V k ++ R)) =
      some (cfg L (rep U (j+k) ++ R)) := by
  induction k generalizing j with
  | zero => simp [carryCost,rep,run0]
  | succ k ih =>
    have h1 := increment v j L (rep V k ++ R)
    have h2 := drain v j L (U ++ rep V k ++ R)
    have h3 := ih (j+1)
    simp only [List.append_assoc] at h1 h2
    have h12 := join0 h1 h2
    rw [← List.append_assoc (rep U j) U, rep_snoc U j] at h12
    have h12' : run0 (p v) (incCost v j+cost v j) (cfg L (rep U j ++ V ++ rep V k ++ R)) = some (cfg L (rep U (j+1) ++ rep V k ++ R)) := by
      simpa only [rep,List.append_assoc] using h12
    have H := join0 h12' h3
    simpa only [carryCost,rep,List.append_assoc,show j+1+k=j+(k+1) by omega] using H

def headCost (v : Variant) (k : Nat) : Nat := 2+4*k+2+sCost v*k
theorem outerHead (v : Variant) (k : Nat) (L : List Bool) :
    run0 (p v) (headCost v k) (cfg L (rep U k)) = some ⟨2,[true,false]++L,rep W k++[true]⟩ := by
  have h1 : run0 (p v) 2 (cfg L (rep U k)) = some ⟨3,[true,false]++L,rep U k⟩ := by cases v <;> rfl
  have h2 := sweepR (p v) 3 [true] [] U U 4 (by intro L R; cases v <;> rfl) k ([false]++L) []
  have h3 : run0 (p v) 2 ⟨3,[true]++rep U k++[false]++L,[]⟩ = some ⟨2,[true]++rep U k++[false]++L,[true]⟩ := by cases v <;> rfl
  have h4 := sweepL (p v) 2 [true] [] U W (sCost v) (by intro L R; cases v <;> rfl) k ([false]++L) [true]
  simp only [List.append_nil,List.nil_append,List.append_assoc] at h1 h2 h3 h4
  exact join0 (join0 (join0 h1 h2) h3) h4

def leftTail (v : Variant) : List Bool := match v with | .b => [true,true] | _ => []

def outerTailCost : Variant → Nat | .b => 25 | .c => 11 | _ => 19

theorem outerCarry (v : Variant) (hv : v = .a ∨ v = .b ∨ v = .d) (k : Nat) :
    run0 (p v) (headCost v (k+1)+outerTailCost v) (cfg [] (rep U (k+1))) =
      some (cfg (leftTail v) (U ++ rep V k ++ U)) := by
  have h := outerHead v (k+1) []
  have ht : run0 (p v) (outerTailCost v) ⟨2,[true,false],rep W (k+1)++[true]⟩ =
      some (cfg (leftTail v) (U ++ [true,true,true] ++ rep W k ++ [true])) := by
    rcases hv with rfl|rfl|rfl <;> rfl
  have H := join0 h ht
  have hr := rot k []
  simp only [List.append_nil,List.append_assoc] at hr
  simp only [List.append_assoc,hr] at H ⊢
  exact H

theorem outerC (k : Nat) :
    run0 (p .c) (headCost .c k+11) (cfg [] (rep U k)) = some (cfg [] (rep V k++U)) := by
  have h := outerHead .c k []
  have ht : run0 (p .c) 11 ⟨2,[true,false],rep W k++[true]⟩ = some (cfg [] ([true,true,true]++rep W k++[true])) := by rfl
  have H := join0 h ht
  have hr := rot k []
  simp only [List.append_nil,List.append_assoc] at hr
  simp only [List.append_assoc,hr] at H
  exact H

theorem outerB (k : Nat) :
    run0 (p .b) (headCost .b k+7) (cfg [true,true] (rep U k)) = some (cfg [] (rep V k++U)) := by
  have h := outerHead .b k [true,true]
  have ht : run0 (p .b) 7 ⟨2,[true,false,true,true],rep W k++[true]⟩ = some (cfg [] ([true,true,true]++rep W k++[true])) := by rfl
  have H := join0 h ht
  have hr := rot k []
  simp only [List.append_nil,List.append_assoc] at hr
  simp only [List.append_assoc,hr] at H
  exact H

def carryGrowCost (v : Variant) (k : Nat) := headCost v (k+1)+outerTailCost v+carryCost v 1 k
theorem carryGrow (v : Variant) (hv : v = .a ∨ v = .b ∨ v = .d) (k : Nat) :
    run0 (p v) (carryGrowCost v k) (cfg [] (rep U (k+1))) = some (cfg (leftTail v) (rep U (k+2))) := by
  have h := outerCarry v hv k
  have h2 := carryDrain v 1 k (leftTail v) U
  rw [show 1+k=k+1 by omega,rep_snoc U (k+1)] at h2
  have H := join0 h (by simpa only [leftTail,rep,List.append_nil,List.append_assoc] using h2)
  exact H

def family (v : Variant) (n : Nat) : Z0 := cfg [] (rep U (match v with | .b => 2*n+1 | _ => n+1))
def growCost (v : Variant) (n : Nat) : Nat := match v with
  | .b => carryGrowCost .b (2*n)+headCost .b (2*n+2)+7+cost .b (2*n+2)
  | .c => headCost .c (n+1)+11+cost .c (n+1)
  | _ => carryGrowCost v n

theorem growth (v : Variant) (n : Nat) : run0 (p v) (growCost v n) (family v n) = some (family v (n+1)) := by
  cases v with
  | a => exact carryGrow .a (Or.inl rfl) n
  | d => exact carryGrow .d (Or.inr (Or.inr rfl)) n
  | c =>
    have H := join0 (outerC (n+1)) (drain .c (n+1) [] U)
    rw [rep_snoc U (n+1)] at H
    exact H
  | b =>
    have h1 := carryGrow .b (Or.inr (Or.inl rfl)) (2*n)
    have h2 := outerB (2*n+2)
    have h3 := drain .b (2*n+2) [] U
    have H := join0 (join0 h1 h2) h3
    rw [rep_snoc U (2*n+2)] at H
    simp only [growCost,family,rep,Nat.add_assoc] at H ⊢
    exact H

def entry : Variant → Nat | .a => 16 | _ => 14

theorem never (v : Variant) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
  never_of_growth (p v) (family v) (entry v) (growCost v)
    (by cases v <;> decide +kernel) (by intro n; cases v <;> simp [growCost,carryGrowCost,headCost,outerTailCost,sCost] <;> omega)
    (growth v) m hm
#print axioms never
end BB6.Agent23C1LBBinary2
