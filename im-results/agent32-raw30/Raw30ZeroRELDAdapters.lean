import Raw30ZeroREPacketGap
import Raw30ZeroRELDLate66Cover
import Raw30ZeroRELDLate69Cover
import Raw30ZeroRELDLate101Cover
import Raw30ZeroRELDLate117Cover
import Raw30ZeroRELDLate118Cover
import Raw30ZeroRELDLate179Cover
import SparseBlankDelay

namespace BB6.Agent32Raw30ZeroRELDAdapters
open BB6Coverage BB6.Agent13BlankDelay

namespace LD8
abbrev table := BB6.Agent32Raw30ZeroREPacketGap.table .LD8
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREPacketGap.ld8 m hm
end LD8

namespace LD66
abbrev table := BB6.Agent32Raw30ZeroRELDLate66Cover.parent
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 100000 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent32Raw30ZeroRELDLate66Cover.safe m hm k d hk hd) (by decide)
end LD66

namespace LD69
abbrev table := BB6.Agent32Raw30ZeroRELDLate69Cover.parent
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 100000 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent32Raw30ZeroRELDLate69Cover.safe m hm k d hk hd) (by decide)
end LD69

namespace LD101
abbrev table := BB6.Agent32Raw30ZeroRELDLate101Cover.parent
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 100000 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent32Raw30ZeroRELDLate101Cover.safe m hm k d hk hd) (by decide)
end LD101

namespace LD117
abbrev table := BB6.Agent32Raw30ZeroRELDLate117Cover.parent
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 100000 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent32Raw30ZeroRELDLate117Cover.safe m hm k d hk hd) (by decide)
end LD117

namespace LD179
abbrev table := BB6.Agent32Raw30ZeroRELDLate179Cover.parent
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 100000 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent32Raw30ZeroRELDLate179Cover.safe m hm k d hk hd) (by decide)
end LD179

namespace LD118
abbrev table := BB6.Agent32Raw30ZeroRELDLate118Cover.parent
theorem safe (m : Machine) (hm : compatible table m) : WeightedBound 100000 m := by
  intro k d hk hd
  exact Nat.le_trans (BB6.Agent32Raw30ZeroRELDLate118Cover.safe m hm k d hk hd) (by decide)
end LD118

#print axioms LD69.safe
#print axioms LD118.safe
#print axioms LD8.never
#print axioms LD101.safe
#print axioms LD117.safe
#print axioms LD179.safe
end BB6.Agent32Raw30ZeroRELDAdapters
