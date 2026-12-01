import Raw132LCGenericL2708
import Raw132LCGenericL735
import Raw132LCGenericL5528
import Raw132LCGenericL6505
import Raw132LCGenericL6509
import Raw132RunStackSymbolic
import FARCheck
import Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCGenericBank
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackGeneric BB6.Agent2RunStackSymbolic

theorem never_of_cert (table : PartialMachine) (C : Certificate) (hc : check C = true)
    (hl : checkLocalAll table C = true) (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,s,z,ht,_,hr,_⟩ := live table C hc hl n
  have hz : (zrun table t start).map project = some z := (run_project table t start).trans hr
  cases h : zrun table t start with
  | none => simp [h] at hz
  | some zz =>
    have H := zrun_sound table m hm t start zz h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    change (run m n blank).bind (run m (t-n)) = some (embed zz) at H
    cases he : run m n blank with
    | none => rw [he] at H; contradiction
    | some c => rfl

namespace L2708
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,2,11,4,13,21,17,6,10,24,22,3]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert table cert graph_checked local_checked m hm)
#print axioms cover
end L2708

namespace L735
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,3,13,16,17,23,10,2,2,24]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert table cert graph_checked local_checked m hm)
#print axioms cover
end L735

namespace L5528
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,0,11,24,13,18,17,23,10,2,10,0]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert table cert graph_checked local_checked m hm)
#print axioms cover
end L5528

namespace L6505
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,15,11,24,13,22,17,19,10,20,3,14]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert table cert graph_checked local_checked m hm)
#print axioms cover
end L6505

namespace L6509
theorem cover (B : Nat) : Cover (WeightedBound B) (FAR.fromCodes [7,15,11,24,13,22,17,19,10,20,3,20]) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_cert table cert graph_checked local_checked m hm)
#print axioms cover
end L6509
end BB6.Agent2Raw132LCGenericBank
