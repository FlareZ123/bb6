import Raw49C80

namespace BB6.Agent19Raw49C80
open BB6Coverage

/-- The nonhalting theorem supplies the exact weighted interface required
    by the Raw49 parent consumer. -/
theorem weighted (m : Machine) (hm : compatible table m) :
    WeightedBound 7014 m := by
  intro n d hn hd
  have h := never m hm (n+1)
  rw [hn.2] at h
  contradiction

#print axioms weighted
end BB6.Agent19Raw49C80
