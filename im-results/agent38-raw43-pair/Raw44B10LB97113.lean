import SweepPumping
import WeightedTNF
set_option maxHeartbeats 0
namespace BB6.Agent38Raw44B10LB97113
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

/- false: 97, 1RB---_1RC0LB_0RD0RE_1LD1LB_0RF0RC_0LD---
   true: 113, 1RB---_1RC0LB_0RD0RE_1LD1LB_0RF0RE_0LD--- -/
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,true,if v then 4 else 2⟩)
  | 5,false => some (some ⟨false,false,3⟩)
  | _,_ => none

abbrev U : List Bool := [true,true]
abbrev Z : List Bool := [false,false]
abbrev J : List Bool := [true,false,true,true]
abbrev K : List Bool := [false,true,true]
abbrev T : List Bool := [true,false]
def stage (n : Nat) : Z0 := ⟨4,J,rep U (n+1)++T⟩
def clock (n : Nat) : Nat := 2*(n+1)+7+2*(n+1)+8

theorem rightRule (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨4,[true]++L,U++R⟩ =
      some ⟨4,[true]++Z++L,R⟩ := by cases v <;> rfl

theorem turn (v : Bool) (L : List Bool) :
    run0 (table v) 7 ⟨4,[true]++L,T⟩ =
      some ⟨3,L,U++T⟩ := by cases v <;> rfl

theorem leftRule (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨3,Z++L,R⟩ = some ⟨3,L,U++R⟩ :=
  by cases v <;> rfl

theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) 8 ⟨3,K,U++R⟩ = some ⟨4,J,U++R⟩ :=
  by cases v <;> rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (clock n) (stage n) = some (stage (n+1)) := by
  have h1 := sweepR (table v) 4 [true] [] U Z 2 (rightRule v) (n+1) K T
  simp only [List.nil_append] at h1
  have h2 := turn v (rep Z (n+1)++K)
  have h3 := sweepL (table v) 3 [] [] Z U 2 (leftRule v) (n+1) K (U++T)
  simp only [List.nil_append] at h3
  have h4 := finish v (rep U n++(U++T))
  have h4' : run0 (table v) 8 ⟨3,K,rep U (n+1)++(U++T)⟩ =
      some ⟨4,J,rep U (n+1)++(U++T)⟩ := by
    simpa only [rep,List.append_assoc] using h4
  have he : rep U (n+1)++(U++T) = rep U ((n+1)+1)++T := by
    rw [← List.append_assoc,rep_snoc]
  simpa only [stage,clock,he] using join0 (join0 (join0 h1 h2) h3) h4'

theorem entry (v : Bool) :
    run0 (table v) 27 ⟨0,[],[]⟩ = some (stage 0) :=
  by cases v <;> decide

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) stage 27 clock (entry v)
    (by intro k; unfold clock; omega) (growth v) m hm

theorem cover (v : Bool) (B : Nat) : Cover (WeightedBound B) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never v m hm)

#print axioms growth
#print axioms never
#print axioms cover
end BB6.Agent38Raw44B10LB97113
