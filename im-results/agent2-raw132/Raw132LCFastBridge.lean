import Raw132RunStackEncoding
import Agent46CanonicalCut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent2Raw132LCFastBank
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper
open BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent2RunStackFast BB6.Agent2RunStackEncoding

theorem never_of_cert (E : Encoding) (table : PartialMachine) (C : Certificate) (hc : check C = true)
    (hl : checkLocalAll E table C = true) (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,s,z,ht,_,hr,_⟩ := live E table C hc hl n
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

#print axioms never_of_cert
end BB6.Agent2Raw132LCFastBank
