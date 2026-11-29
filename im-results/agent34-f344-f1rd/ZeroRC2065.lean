import ZeroRC2065Raw

namespace BB6.Agent34F344F1.ZeroRC2065
open BB6Coverage BB6Coverage.Agent31Pump

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,_,hr⟩ := live n
  have hz : (BB6Coverage.Agent50Zipper.zrun table t start).map project = some (root w) :=
    (run_project table t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun table t start with
  | none => simp [h] at hz
  | some a =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound table m hm t start a h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms never
end BB6.Agent34F344F1.ZeroRC2065
