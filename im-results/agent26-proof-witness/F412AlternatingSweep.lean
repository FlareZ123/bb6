import F412Partition
import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent26F412AlternatingSweep
open BB6Coverage BB6.Agent26F412Graft BB6Coverage.Agent31Pump
open BB6.Agent13BlankDelay

/-- A1=1RD; F0=0RA (fast) or 1LE (slow); E1=1RF. B1 is the sole hole. -/
def p (slow : Bool) : PartialMachine :=
  refine (refine (fChild (6 : Fin 9) ⟨true,true,3⟩)
    (5,false) (some (if slow then ⟨true,false,4⟩ else ⟨false,true,0⟩)))
    (4,true) (some ⟨true,true,5⟩)

def pair : List Bool := [false,true]
def quad : List Bool := pair ++ pair
def rcost (slow : Bool) : Nat := if slow then 6 else 4

def C (n : Nat) : Z0 := ⟨2,[],[true,true] ++ rep quad n ++ [false,true,false]⟩

theorem entry (slow : Bool) :
    run0 (p slow) (if slow then 90 else 86) ⟨0,[],[]⟩ = some (C 2) := by
  cases slow <;> decide

theorem initA (slow : Bool) (R : List Bool) :
    run0 (p slow) 2 ⟨2,[],[true,true] ++ R⟩ =
      some ⟨0,[true,false,true],R⟩ := by
  cases slow <;> rfl

theorem right4 (slow : Bool) (L R : List Bool) :
    run0 (p slow) (rcost slow) ⟨0,[true] ++ L,quad ++ R⟩ =
      some ⟨0,[true] ++ quad ++ L,R⟩ := by
  cases slow <;> rfl

theorem turn (slow : Bool) (L : List Bool) :
    run0 (p slow) (rcost slow+8) ⟨0,[true] ++ L,[false,true,false]⟩ =
      some ⟨2,[true] ++ pair ++ L,[true,true,false]⟩ := by
  cases slow <;> rfl

theorem left4 (slow : Bool) (L R : List Bool) :
    run0 (p slow) 12 ⟨2,[true] ++ quad ++ L,[true,true] ++ R⟩ =
      some ⟨2,[true] ++ L,[true,true] ++ quad ++ R⟩ := by
  cases slow <;> rfl

theorem finish (slow : Bool) (R : List Bool) :
    run0 (p slow) 6 ⟨2,[true],[true,true] ++ R⟩ =
      some ⟨2,[],[true,true] ++ pair ++ R⟩ := by
  cases slow <;> rfl

theorem pair_comm (n : Nat) : pair ++ rep quad n = rep quad n ++ pair := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep, List.append_assoc, ← ih]
    rfl

theorem pair_sandwich (n : Nat) :
    pair ++ rep quad n ++ pair = rep quad (n+1) := by
  rw [pair_comm n, List.append_assoc]
  change rep quad n ++ quad = rep quad (n+1)
  rw [rep_snoc]
  rfl

theorem growth (slow : Bool) (n : Nat) :
    run0 (p slow) ((rcost slow+12)*n + (rcost slow+28)) (C n) = some (C (n+1)) := by
  have h1 : run0 (p slow) 2 (C n) =
      some ⟨0,[true] ++ pair, rep quad n ++ [false,true,false]⟩ := by
    simpa only [C, pair, List.append_assoc, List.cons_append, List.nil_append] using
      initA slow (rep quad n ++ [false,true,false])
  have h2 := sweepR (p slow) 0 [true] [] quad quad (rcost slow)
    (by intro L R; simpa only [List.nil_append] using right4 slow L R) n pair [false,true,false]
  have h2' : run0 (p slow) (rcost slow*n)
      ⟨0,[true] ++ pair,rep quad n ++ [false,true,false]⟩ =
      some ⟨0,[true] ++ (rep quad n ++ pair),[false,true,false]⟩ := by
    simpa only [List.nil_append,List.append_assoc] using h2
  have h3 : run0 (p slow) (rcost slow+8)
      ⟨0,[true] ++ (rep quad n ++ pair),[false,true,false]⟩ =
      some ⟨2,[true] ++ rep quad (n+1),[true,true,false]⟩ := by
    have h := turn slow (rep quad n ++ pair)
    rw [List.append_assoc [true] pair _, ← List.append_assoc pair (rep quad n) pair, pair_sandwich n] at h
    exact h
  have h4 := sweepL (p slow) 2 [true] [true,true] quad quad 12
    (left4 slow) (n+1) [] [false]
  have h4' : run0 (p slow) (12*(n+1))
      ⟨2,[true] ++ rep quad (n+1),[true,true,false]⟩ =
      some ⟨2,[true],[true,true] ++ (rep quad (n+1) ++ [false])⟩ := by
    simpa only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using h4
  have h5 : run0 (p slow) 6
      ⟨2,[true],[true,true] ++ (rep quad (n+1) ++ [false])⟩ = some (C (n+1)) := by
    have h := finish slow (rep quad (n+1) ++ [false])
    rw [List.append_assoc [true,true] pair _, ← List.append_assoc pair (rep quad (n+1)) [false], pair_comm (n+1), List.append_assoc] at h
    simpa only [C,pair,List.append_assoc,List.cons_append,List.nil_append] using h
  have H := join0 (join0 (join0 (join0 h1 h2') h3) h4') h5
  have ht : 2 + rcost slow*n + (rcost slow+8) + 12*(n+1) + 6 =
      (rcost slow+12)*n + (rcost slow+28) := by
    cases slow <;> simp [rcost] <;> omega
  rw [ht] at H
  exact H

theorem never (slow : Bool) (m : Machine) (hm : compatible (p slow) m) :
    NeverHalts m := by
  apply never_of_growth (p slow) (fun n => C (n+2))
    (if slow then 90 else 86)
    (fun n => (rcost slow+12)*(n+2)+(rcost slow+28)) (entry slow) _ _ m hm
  · intro n
    cases slow <;> simp [rcost] <;> omega
  · intro n
    rw [show n+1+2 = n+2+1 by omega]
    exact growth slow (n+2)

theorem cover (slow : Bool) (B : Nat) (m : Machine)
    (hm : compatible (p slow) m) : WeightedBound B m :=
  weighted_never B m (never slow m hm)

#print axioms entry
#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent26F412AlternatingSweep
