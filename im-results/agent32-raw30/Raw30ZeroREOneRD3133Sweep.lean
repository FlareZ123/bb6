import SweepPumping
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREOneRD3133Sweep
open BB6Coverage BB6Coverage.Agent31Pump

-- false = row 31; true = row 33.
def table (variant : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨variant,true,5⟩)
  | 5,false => if variant then some (some ⟨false,true,3⟩) else some (some ⟨false,false,1⟩)
  | _,_ => none

def cycleCost (variant : Bool) : Nat := if variant then 5 else 7
def exitCost (variant : Bool) : Nat := if variant then 3 else 5
def b : List Bool := [false,false,true]
def w : List Bool := [true,true,false]

theorem entryFour (v : Bool) (L R : List Bool) :
    run0 (table v) 6 ⟨0,false::L,false::false::false::true::R⟩ =
      some ⟨4,true::false::true::true::true::L,R⟩ := by cases v <;> rfl

theorem entryTwo (v : Bool) (L R : List Bool) :
    run0 (table v) 3 ⟨0,false::L,false::true::true::R⟩ =
      some ⟨4,true::false::true::true::L,R⟩ := by cases v <;> rfl

theorem cycle (v : Bool) (L R : List Bool) :
    run0 (table v) (cycleCost v) ⟨4,[true,false]++L,b++R⟩ =
      some ⟨4,[true,false]++w++L,R⟩ := by cases v <;> rfl

theorem sweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (cycleCost v*n) ⟨4,[true,false]++L,rep b n++R⟩ =
      some ⟨4,[true,false]++rep w n++L,R⟩ :=
  sweepR (table v) 4 [true,false] [] b w (cycleCost v)
    (by intro L R; simpa only [List.nil_append] using cycle v L R) n L R

theorem exitSweep (v : Bool) (L R : List Bool) :
    run0 (table v) (exitCost v) ⟨4,true::false::L,false::true::R⟩ =
      some ⟨0,false::true::false::L,false::R⟩ := by cases v <;> rfl

-- The two machines encounter exactly the same hole following this sweep.
theorem nextHole (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨4,true::false::L,true::R⟩ = none := by cases v <;> rfl

theorem sweepFour (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (6+cycleCost v*n+exitCost v)
      ⟨0,false::L,[false,false,false,true]++rep b n++[false,true]++R⟩ =
    some ⟨0,[false,true,false]++rep w n++[true,true,true]++L,false::R⟩ := by
  have h1 := entryFour v L (rep b n++[false,true]++R)
  have h2 := sweep v n (true::true::true::L) ([false,true]++R)
  have h3 := exitSweep v (rep w n++true::true::true::L) R
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2 h3 ⊢
  exact join0 (join0 h1 h2) h3

theorem sweepTwo (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (3+cycleCost v*n+exitCost v)
      ⟨0,false::L,[false,true,true]++rep b n++[false,true]++R⟩ =
    some ⟨0,[false,true,false]++rep w n++[true,true]++L,false::R⟩ := by
  have h1 := entryTwo v L (rep b n++[false,true]++R)
  have h2 := sweep v n (true::true::L) ([false,true]++R)
  have h3 := exitSweep v (rep w n++true::true::L) R
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h1 h2 h3 ⊢
  exact join0 (join0 h1 h2) h3

#print axioms sweepFour
#print axioms sweepTwo
#print axioms nextHole
end BB6.Agent32Raw30ZeroREOneRD3133Sweep
