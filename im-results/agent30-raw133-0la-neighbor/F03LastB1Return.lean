import HardRootChecks
import SweepPumping
import Lean.Elab.Tactic.Omega

/-! Exact arbitrary-tail A0 return calculus for the final F03 B1-hole table.
The current bit is included in the argument R of z. All listed finite
runs are literal primitive transitions, with no simulation extrapolation. -/
namespace BB6.Agent30F03LastB1
open BB6Coverage BB6.Agent19HardRoot BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
open BB6Coverage.Agent31Pump
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def parent : PartialMachine :=
  forgetHaltRows (literal [some ⟨true,true,1⟩, some ⟨false,false,5⟩,
    some ⟨true,true,2⟩, none, some ⟨false,true,3⟩, some ⟨true,true,3⟩,
    some ⟨true,false,4⟩, some ⟨true,true,2⟩, some ⟨false,false,0⟩,
    some ⟨false,true,4⟩, some ⟨true,false,0⟩, some ⟨false,false,3⟩])

def z (q : Fin 6) (L R : List Bool) : Z0 := ⟨q,R.headD false::L,R.tail⟩

def pairs : List Bool → List Bool
  | [] => []
  | a::w => a::true::pairs w

def fpair (a : Bool) : List Bool := if a then [false,true] else [true,false]
def fwords : List Bool → List Bool
  | [] => []
  | a::w => fpair a ++ fwords w

def backCost : List Bool → Nat
  | [] => 0
  | a::w => (if a then 6 else 2) + backCost w

theorem begin_scan (L R : List Bool) :
    run0 parent 2 (z 0 L (false::false::R)) =
      some (z 2 (true::true::L) R) := by rfl

theorem scan_pair (a : Bool) (L R : List Bool) :
    run0 parent 2 (z 2 L (a::true::R)) =
      some (z 2 (true::a::L) R) := by cases a <;> rfl

theorem scan (w L R : List Bool) :
    run0 parent (2*w.length) (z 2 L (pairs w ++ R)) =
      some (z 2 ((pairs w).reverse ++ L) R) := by
  induction w generalizing L with
  | nil => rfl
  | cons a w ih =>
    have h := join0 (scan_pair a L (pairs w ++ R)) (ih (true::a::L))
    simpa [pairs,List.reverse_cons,List.reverse_append,List.append_assoc,
      show 2*(w.length+1)=2+2*w.length by omega] using h

theorem zero_turn (L R : List Bool) :
    run0 parent 3 (z 2 (true::L) (false::false::R)) =
      some (z 0 L (true::false::true::R)) := by rfl

theorem one_turn (L R : List Bool) :
    run0 parent 4 (z 2 L (true::false::R)) =
      some (z 4 (false::false::L) R) := by rfl

theorem zeros_snoc (m : Nat) (L : List Bool) :
    rep [false] m ++ false::L = false::(rep [false] m ++ L) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rep,ih]

theorem erase_ones (m : Nat) (L R : List Bool) :
    run0 parent m (z 4 L (rep [true] m ++ false::R)) =
      some (z 4 (rep [false] m ++ L) (false::R)) := by
  induction m generalizing L with
  | zero => rfl
  | succ m ih =>
    have h1 : run0 parent 1 (z 4 L (true::(rep [true] m ++ false::R))) =
        some (z 4 (false::L) (rep [true] m ++ false::R)) := by rfl
    have h := join0 h1 (ih (false::L))
    simpa [rep,zeros_snoc,Nat.add_comm] using h

theorem erase_finish (L R : List Bool) :
    run0 parent 1 (z 4 (false::L) (false::R)) =
      some (z 0 L (false::false::R)) := by rfl

theorem pairs_append (u v : List Bool) : pairs (u++v) = pairs u ++ pairs v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [pairs,ih]

theorem reverse_pairs_shift (w L : List Bool) :
    (pairs w).reverse ++ true::L =
      true::(pairs w.reverse ++ L) := by
  induction w generalizing L with
  | nil => rfl
  | cons a w ih =>
    simpa [pairs,List.reverse_cons,pairs_append,List.append_assoc] using ih (a::true::L)

theorem left_pair (a : Bool) (L R : List Bool) :
    run0 parent (if a then 6 else 2) (z 0 (a::true::L) (true::R)) =
      some (z 0 L (true::(fpair a ++ R))) := by cases a <;> rfl

theorem fwords_append (u v : List Bool) : fwords (u++v) = fwords u ++ fwords v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [fwords,ih,List.append_assoc]

theorem back (w L R : List Bool) :
    run0 parent (backCost w) (z 0 (pairs w ++ L) (true::R)) =
      some (z 0 L (true::(fwords w.reverse ++ R))) := by
  induction w generalizing R with
  | nil => rfl
  | cons a w ih =>
    have h := join0 (left_pair a (pairs w ++ L) R) (ih (fpair a++R))
    simpa [pairs,backCost,List.reverse_cons,fwords_append,fwords,List.append_assoc] using h

theorem token_1001 (L R : List Bool) :
    run0 parent 4 (z 0 (true::false::false::true::L) (true::R)) =
      some (z 0 L (true::false::true::false::false::R)) := by rfl

theorem finish_101 (L R : List Bool) :
    run0 parent 6 (z 0 (true::false::true::L) (true::R)) =
      some (z 0 (false::L) (false::false::false::R)) := by rfl

theorem finish_1000 (L R : List Bool) :
    run0 parent 4 (z 0 (true::false::false::false::L) (true::R)) =
      some (z 0 L (false::false::true::false::false::R)) := by rfl

theorem bad_00 (L R : List Bool) :
    run0 parent 4 (z 0 (false::false::L) (true::R)) = none := by rfl

theorem push_return (w : List Bool) (m : Nat) (L Y : List Bool) :
    run0 parent (7+2*w.length+m)
      (z 0 L (false::false::(pairs w ++ true::false::(rep [true] m ++ false::Y)))) =
      some (z 0 (rep [false] (m+1) ++ (pairs w).reverse ++ true::true::L)
        (false::false::Y)) := by
  have h1 := begin_scan L (pairs w ++ true::false::(rep [true] m ++ false::Y))
  have h2 := scan w (true::true::L) (true::false::(rep [true] m ++ false::Y))
  have h3 := one_turn ((pairs w).reverse ++ true::true::L) (rep [true] m ++ false::Y)
  have h4 := erase_ones m (false::false::((pairs w).reverse ++ true::true::L)) Y
  have h4' : run0 parent m
      (z 4 (false::false::((pairs w).reverse ++ true::true::L)) (rep [true] m ++ false::Y)) =
      some (z 4 (false::(rep [false] (m+1) ++ (pairs w).reverse ++ true::true::L)) (false::Y)) := by
    simpa [rep,List.append_assoc,zeros_snoc] using h4
  have h5 := erase_finish (rep [false] (m+1) ++ (pairs w).reverse ++ true::true::L) Y
  have h := join0 (join0 (join0 (join0 h1 h2) h3) h4') h5
  rw [show 7+2*w.length+m=2+2*w.length+4+m+1 by omega]
  exact h

theorem pop_prelude (w L Y : List Bool) :
    run0 parent (5+2*w.length+backCost w.reverse)
      (z 0 L (false::false::(pairs w ++ false::false::Y))) =
      some (z 0 (true::L) (true::(fwords w ++ false::true::Y))) := by
  have h1 := begin_scan L (pairs w ++ false::false::Y)
  have h2 := scan w (true::true::L) (false::false::Y)
  rw [reverse_pairs_shift w (true::L)] at h2
  have h3 := zero_turn (pairs w.reverse ++ true::L) Y
  have h4 := back w.reverse (true::L) (false::true::Y)
  rw [List.reverse_reverse] at h4
  have h := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 5+2*w.length+backCost w.reverse=2+2*w.length+3+backCost w.reverse by omega]
  exact h

inductive Tok where
  | p01 | p11 | p1001
  deriving DecidableEq, Repr

def tokIn : Tok → List Bool
  | .p01 => [false,true]
  | .p11 => [true,true]
  | .p1001 => [true,false,false,true]

def tokOut : Tok → List Bool
  | .p01 => [true,false]
  | .p11 => [false,true]
  | .p1001 => [false,true,false,false]

def tokCost : Tok → Nat
  | .p01 => 2
  | .p11 => 6
  | .p1001 => 4

def tokWords : List Tok → List Bool
  | [] => []
  | t::ts => tokIn t ++ tokWords ts

def tokOutputs : List Tok → List Bool
  | [] => []
  | t::ts => tokOut t ++ tokOutputs ts

def tokensCost : List Tok → Nat
  | [] => 0
  | t::ts => tokCost t + tokensCost ts

theorem tok_run (t : Tok) (L R : List Bool) :
    run0 parent (tokCost t) (z 0 (tokIn t ++ L) (true::R)) =
      some (z 0 L (true::(tokOut t ++ R))) := by
  cases t <;> rfl

theorem tokOutputs_append (u v : List Tok) :
    tokOutputs (u++v) = tokOutputs u ++ tokOutputs v := by
  induction u with
  | nil => rfl
  | cons t u ih => simp [tokOutputs,ih,List.append_assoc]

theorem tokens_run (ts : List Tok) (L R : List Bool) :
    run0 parent (tokensCost ts) (z 0 (tokWords ts ++ L) (true::R)) =
      some (z 0 L (true::(tokOutputs ts.reverse ++ R))) := by
  induction ts generalizing R with
  | nil => rfl
  | cons t ts ih =>
    have h := join0 (tok_run t (tokWords ts ++ L) R) (ih (tokOut t ++ R))
    simpa [tokWords,tokensCost,List.reverse_cons,tokOutputs_append,tokOutputs,List.append_assoc] using h

theorem pop101 (w : List Bool) (ts : List Tok) (L X Y : List Bool)
    (hL : true::L = tokWords ts ++ true::false::true::X) :
    run0 parent (5+2*w.length+backCost w.reverse+tokensCost ts+6)
      (z 0 L (false::false::(pairs w ++ false::false::Y))) =
      some (z 0 (false::X)
        (false::false::false::(tokOutputs ts.reverse ++ fwords w ++ false::true::Y))) := by
  have h1 := pop_prelude w L Y
  rw [hL] at h1
  have h2 := tokens_run ts (true::false::true::X) (fwords w ++ false::true::Y)
  have h3 := finish_101 X (tokOutputs ts.reverse ++ (fwords w ++ false::true::Y))
  simpa only [List.append_assoc] using join0 (join0 h1 h2) h3

theorem pop1000 (w : List Bool) (ts : List Tok) (L X Y : List Bool)
    (hL : true::L = tokWords ts ++ true::false::false::false::X) :
    run0 parent (5+2*w.length+backCost w.reverse+tokensCost ts+4)
      (z 0 L (false::false::(pairs w ++ false::false::Y))) =
      some (z 0 X
        (false::false::true::false::false::(tokOutputs ts.reverse ++ fwords w ++ false::true::Y))) := by
  have h1 := pop_prelude w L Y
  rw [hL] at h1
  have h2 := tokens_run ts (true::false::false::false::X) (fwords w ++ false::true::Y)
  have h3 := finish_1000 X (tokOutputs ts.reverse ++ (fwords w ++ false::true::Y))
  simpa only [List.append_assoc] using join0 (join0 h1 h2) h3

theorem pop_bad (w : List Bool) (ts : List Tok) (L X Y : List Bool)
    (hL : true::L = tokWords ts ++ false::false::X) :
    run0 parent (5+2*w.length+backCost w.reverse+tokensCost ts+4)
      (z 0 L (false::false::(pairs w ++ false::false::Y))) = none := by
  have h1 := pop_prelude w L Y
  rw [hL] at h1
  have h2 := tokens_run ts (false::false::X) (fwords w ++ false::true::Y)
  have h := join0 h1 h2
  rw [run0_add,h]
  exact bad_00 X (tokOutputs ts.reverse ++ (fwords w ++ false::true::Y))

#print axioms push_return
#print axioms pop101
#print axioms pop1000
#print axioms pop_bad
#print axioms scan
#print axioms erase_ones
#print axioms reverse_pairs_shift
#print axioms back
#print axioms bad_00
end BB6.Agent30F03LastB1
