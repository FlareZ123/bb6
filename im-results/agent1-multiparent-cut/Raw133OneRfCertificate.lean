import Raw133OneRfMacro
import Raw133OneRfMacroChecked
import WeightedTNF
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6Coverage.Agent1Raw133OneRf
open Agent31Pump Agent50Zipper BB6.Agent13BlankDelay

theorem all_time_never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro n
  obtain ⟨t,L,R,ht,hgood,hr⟩ := arbitrarilyLong BB6.Agent1Raw133OneRfData.checked n
  have hz : (zrun p t Agent31Pump.start).map project = some (cfg L R) :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms all_time_never
end BB6Coverage.Agent1Raw133OneRf

namespace BB6Generated.Raw133OneRf
open BB6Coverage BB6.Agent13BlankDelay BB6Coverage.Agent1Raw133OneRf
def sourceTable : PartialMachine := p
theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 2000 m :=
  weighted_never 2000 m (all_time_never m hm)
#print axioms safe
end BB6Generated.Raw133OneRf
