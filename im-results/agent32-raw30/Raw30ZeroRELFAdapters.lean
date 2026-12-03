import Raw30ZeroREPacketGap
import Raw30ZeroREOneLF52_53
import Raw30ZeroRELF91Cover
import SparseBlankDelay

namespace BB6.Agent32Raw30ZeroRELFAdapters
open BB6Coverage BB6.Agent13BlankDelay

namespace LF41
abbrev table := BB6.Agent32Raw30ZeroREPacketGap.table .LF41
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREPacketGap.lf41 m hm
end LF41

namespace LF42
abbrev table := BB6.Agent32Raw30ZeroREPacketGap.table .LF42
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREPacketGap.lf42 m hm
end LF42

namespace LF52
abbrev table := BB6.Agent32Raw30ZeroREOneLF52_53.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneLF52_53.LF52 m hm
end LF52

namespace LF53
abbrev table := BB6.Agent32Raw30ZeroREOneLF52_53.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREOneLF52_53.LF53 m hm
end LF53

namespace LF91
abbrev table := BB6.Agent32Raw30ZeroRELF91Cover.parent
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 400000 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent32Raw30ZeroRELF91Cover.safe m hm k d hk hd) (by decide)
end LF91

#print axioms LF41.never
#print axioms LF42.never
#print axioms LF52.never
#print axioms LF53.never
#print axioms LF91.safe
end BB6.Agent32Raw30ZeroRELFAdapters
