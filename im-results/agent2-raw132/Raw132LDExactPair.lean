import Raw132LDRunBridge
import Agent46CanonicalCut

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LDExactPair
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2Raw132LDRunBridge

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

/-- Literal 1LE/10147, with C1=0RA and E1=1LE. -/
theorem cover10147 (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,1,17,20,14,18,5,0]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never false m hm)

/-- Literal 1LF/14341, with C1=0RA. -/
theorem cover14341 (B : Nat) :
    Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,1,17,11,14,22,22,0]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never true m hm)

#print axioms never
#print axioms cover10147
#print axioms cover14341

end BB6.Agent2Raw132LDExactPair
