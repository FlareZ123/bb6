import H215Nested
import H215Transport
namespace H215
theorem lift_critical_nested {c : BB6Coverage.Config} (m t r : Nat)
  (h : 9*m+1 = r+2*t) (hc : relative c = critical m) :
  ∃ e, BB6Coverage.run table (criticalPrefixCost m + innerTotal t) c = some e ∧
    relative e = inner t r (K (Z (2*m) blank)) := by
  apply lift_run
  rw [hc]
  exact critical_nested m t r h
#print axioms lift_critical_nested
end H215
