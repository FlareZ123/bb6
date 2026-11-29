import RosterWeightedGroup356Chunked

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.RosterMerge

/-- Compact checkpoint tape. Bit zero is nearest the head. -/
def longBits (v n : Nat) : List Bool :=
  (List.range n).map (fun i => v.testBit i)

def longCfg (q l ln r rn : Nat) : RelCfg :=
  ⟨Fin.ofNat 6 q, longBits l ln, longBits r rn⟩

end BB6.RosterMerge
