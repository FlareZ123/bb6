import CanonicalPartial
import Raw49C80

namespace BB6.Agent19Raw49C80
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50TNFPilot

/-- The 84-step local macro is independent of the entire untouched suffix. -/
theorem opaqueTail (X : List Bool) :
    run0 table 84 ⟨0, [false,true], prefix ++ X⟩ =
      some ⟨0, [false,true], prefix ++ block ++ X⟩ := by rfl

/-- The family recurrence is an instance of the arbitrary-suffix macro. -/
theorem growthFromOpaqueTail (n : Nat) :
    run0 table 84 (family n) = some (family (n+1)) := by
  simpa [family, rep] using opaqueTail (rep block n)

/-- The exact C80 table has the same A0 root as the Raw49 parent. -/
theorem root :
    table initialSlot = some (some ⟨true,true,1⟩) := by decide

/-- The nonhalting theorem supplies the exact weighted interface required
    by the Raw49 parent consumer. -/
theorem weighted (m : Machine) (hm : compatible table m) :
    WeightedBound 7014 m := by
  intro n d hn hd
  have h := never m hm (n+1)
  rw [hn.2] at h
  contradiction

/-- Transfer the exact-table bound to quotient-compatible completions,
    matching the consumer used by Raw49Cut.parent_cut. -/
theorem quotientSafe (m : Machine) (hm : TNFQuotientCompatible table m) :
    WeightedBound 7014 m :=
  BB6.Agent50TNFPilot.quotientSafe root weighted m hm

#print axioms opaqueTail
#print axioms growthFromOpaqueTail
#print axioms root
#print axioms weighted
#print axioms quotientSafe
end BB6.Agent19Raw49C80
