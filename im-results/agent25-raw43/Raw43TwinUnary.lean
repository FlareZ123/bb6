import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw43TwinUnary
open BB6Coverage BB6Coverage.Agent31Pump

/-! The M82 and M366 runs coincide at step 47. Both alternate two sweeps
and increase their zero and one blocks by one per return. -/
def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => if v then none else some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨false,true,1⟩)
  | 4,false => some (some ⟨true,false,if v then 5 else 0⟩)
  | 4,true => some (some ⟨false,false,if v then 0 else 5⟩)
  | 5,false => some (some ⟨true,true,1⟩)
  | 5,true => if v then some (some ⟨false,false,1⟩) else none
  | _,_ => none

def Z (n : Nat) := rep [false] n
def O (n : Nat) := rep [true] n
def core : List Bool := [true,false,false,true,true,false,false]
def family (n : Nat) : Z0 := ⟨3,Z (n+7) ++ core ++ O (n+1),[]⟩

theorem first (v : Bool) : run0 (table v) 89 ⟨0,[],[]⟩ = some (family 0) := by cases v <;> decide

theorem sweepLeft (v : Bool) (n : Nat) (l r : List Bool) : run0 (table v) n ⟨3,Z n ++ l,r⟩ = some ⟨3,l,O n ++ r⟩ := by
  have one (L R : List Bool) : run0 (table v) 1 ⟨3,[]++[false]++L,[]++R⟩ = some ⟨3,[]++L,[]++[true]++R⟩ := by rfl
  simpa only [Z,O,Nat.one_mul,List.nil_append,List.append_nil] using sweepL (table v) 3 [] [] [false] [true] 1 one n l r

theorem middle (v : Bool) (l r : List Bool) :
    run0 (table v) 52 ⟨3,core ++ [true] ++ l,[true,true,true,true,true,true,true] ++ r⟩ =
      some ⟨2,[true,true] ++ core.tail ++ [true,true] ++ l,[true,true,true,true,true] ++ r⟩ := by
  cases v <;> rfl

theorem sweepRight (v : Bool) (n : Nat) (l r : List Bool) : run0 (table v) n ⟨2,true::l,O n ++ r⟩ = some ⟨2,true::(Z n ++ l),r⟩ := by
  have one (L R : List Bool) : run0 (table v) 1 ⟨2,[true]++L,[]++[true]++R⟩ = some ⟨2,[true]++[false]++L,[]++R⟩ := by rfl
  simpa only [Z,O,Nat.one_mul,List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using sweepR (table v) 2 [true] [] [true] [false] 1 one n l r

theorem finish (v : Bool) (l : List Bool) : run0 (table v) 2 ⟨2,true::l,[]⟩ = some ⟨3,false::false::false::l,[]⟩ := by rfl

theorem growth (v : Bool) (n : Nat) : run0 (table v) (2*n+66) (family n) = some (family (n+1)) := by
  have h0 : run0 (table v) (n+7) (family n) = some ⟨3,core ++ O (n+1),O (n+7)⟩ := by
    simpa only [family,List.append_assoc,List.append_nil] using sweepLeft v (n+7) (core ++ O (n+1)) []
  have h1 : run0 (table v) 52 ⟨3,core ++ O (n+1),O (n+7)⟩ = some ⟨2,true::core ++ O (n+2),O (n+5)⟩ := by
    simpa only [O,core,rep,List.append_assoc,List.cons_append,List.nil_append,List.tail_cons] using middle v (O n) (O n)
  have h2 := sweepRight v (n+5) (core ++ O (n+2)) []
  simp only [List.append_nil] at h2
  have h3 := finish v (Z (n+5) ++ core ++ O (n+2))
  simp only [List.append_assoc] at h3
  have H := join0 h0 (join0 h1 (join0 h2 h3))
  rw [show n+7+(52+(n+5+2)) = 2*n+66 by omega] at H
  simpa only [family,Z,rep,List.append_assoc,List.cons_append,List.nil_append] using H

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  apply never_of_growth (table v) family 89 (fun n => 2*n+66) (first v)
  · intro n; omega
  · exact growth v
  · exact hm
#print axioms never
end BB6.Agent25Raw43TwinUnary
