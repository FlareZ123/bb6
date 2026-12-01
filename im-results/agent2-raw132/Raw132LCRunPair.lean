import Raw132LCRunBridge
import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LCRunPair
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2Raw132LCRunBridge

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,s,z,ht,_,hr,_⟩ := live v n
  have hz : (zrun (table v) t start).map project = some z :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some zz =>
    have H := zrun_sound (table v) m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed zz) at H
    cases he : run m n blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

/-- Literal 2006, with C1=0LB and E1 unassigned. -/
theorem cover2006 (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,0,11,3,13,4,17,21,10,24,22,0]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never false m hm)

/-- Literal 2009, with C1=1RB and E1 unassigned. -/
theorem cover2009 (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,0,11,3,13,7,17,21,10,24,22,0]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never true m hm)

#print axioms never
#print axioms cover2006
#print axioms cover2009

end BB6.Agent2Raw132LCRunPair
