import H215ExitMore
import H215Transport
namespace H215
theorem lift_critical_mod48_twentyEight {c : BB6Coverage.Config} (u : Nat)
  (hc : relative c = critical (16*u+9)) :
  ∃ e, BB6Coverage.run table (criticalPrefixCost (16*u+9)+innerTotal (72*u+41)+(7128*u*u+9580*u+3229)) c = some e ∧
    relative e = A0 (pre [true,true] (P (39*u+27) (Ones (18*u+9)
      (P (432*u+254) (J (72*u+41) (cons true blank)))))) (cons true blank) := by
  apply lift_run
  rw [hc]
  exact critical_mod48_twentyEight u
#print axioms lift_critical_mod48_twentyEight
end H215
