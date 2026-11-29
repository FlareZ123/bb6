import SweepPumping
import Lean.Elab.Tactic.Omega

namespace BB6.Agent36Raw41Child013Leaf115119
open BB6Coverage BB6Coverage.Agent31Pump
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- The two machines differ in the middle of a four-step detour,
but have identical macro transitions and blank-start entry. -/
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => if v then none else some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,false,1⟩)
  | 4,true => if v then some (some ⟨false,false,5⟩) else some (some ⟨false,false,4⟩)
  | 5,false => if v then some (some ⟨true,false,4⟩) else none
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

def T : List Bool := [true,true,true,false]
def Q : List Bool := [false,false,true,false]
def tail : List Bool := [true,true]
def S : List Bool := [false]++tail
def family (n : Nat) : Z0 := ⟨2,[false]++rep T n++tail,[]⟩

theorem first (v : Bool) (L : List Bool) :
    run0 (table v) 14 ⟨2,[false]++T++L,[]⟩ =
      some ⟨2,[false]++L,[false]++Q⟩ := by cases v <;> rfl

theorem left_one (v : Bool) (L R : List Bool) :
    run0 (table v) 14 ⟨2,[false]++T++L,[false]++R⟩ =
      some ⟨2,[false]++L,[false]++Q++R⟩ := by cases v <;> rfl

theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) 15 ⟨2,S,[false]++Q++R⟩ =
      some ⟨2,S,[true,false]++Q++R⟩ := by cases v <;> rfl

theorem right_one (v : Bool) (L R : List Bool) :
    run0 (table v) 4 ⟨2,[false]++L,[true,false]++Q++R⟩ =
      some ⟨2,[false]++T++L,[true,false]++R⟩ := by cases v <;> rfl

theorem right_last (v : Bool) (L : List Bool) :
    run0 (table v) 4 ⟨2,[false]++L,[true,false]⟩ =
      some ⟨2,[false]++T++L,[]⟩ := by cases v <;> rfl

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (18*n+19) (family n) = some (family (n+1)) := by
  cases n with
  | zero => cases v <;> rfl
  | succ n =>
      have h0 : run0 (table v) 14 (family (n+1)) =
          some ⟨2,[false]++rep T n++tail,[false]++Q⟩ := by
        simpa only [family,rep,List.append_assoc] using first v (rep T n++tail)
      have h1 := sweepL (table v) 2 [false] [false] T Q 14 (left_one v) n tail Q
      have h1' : run0 (table v) (14*n)
          ⟨2,[false]++rep T n++tail,[false]++Q⟩ =
          some ⟨2,S,[false]++Q++rep Q n⟩ := by
        simpa only [S,List.append_assoc,rep_snoc Q n] using h1
      have h2 := finish v (rep Q n)
      have h3 := sweepR (table v) 2 [false] [true,false] Q T 4 (right_one v) (n+1) tail []
      have h3' : run0 (table v) (4*(n+1)) ⟨2,S,[true,false]++Q++rep Q n⟩ =
          some ⟨2,[false]++rep T (n+1)++tail,[true,false]⟩ := by
        simpa only [S,rep,List.append_nil,List.append_assoc] using h3
      have h4 : run0 (table v) 4 ⟨2,[false]++rep T (n+1)++tail,[true,false]⟩ =
          some (family (n+2)) := by
        simpa only [family,rep,List.append_assoc] using right_last v (rep T (n+1)++tail)
      rw [show 18*(n+1)+19 = 14+14*n+15+4*(n+1)+4 by omega]
      exact join0 (join0 (join0 (join0 h0 h1') h2) h3') h4

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  apply never_of_growth (table v) family 2 (fun n => 18*n+19) _ _ (growth v) m hm
  · cases v <;> rfl
  · intro n; omega

#print axioms growth
#print axioms never
end BB6.Agent36Raw41Child013Leaf115119
