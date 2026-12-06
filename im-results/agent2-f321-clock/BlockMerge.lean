import BlockTrace

namespace BB6.Agent2F321BlockMerge

open BB6.Agent2F321Clock
open BB6.Agent2F321BlockTrace

/-- Concatenate adjacent homogeneous High blocks into one High block. -/
theorem HighTrace.append {j k a d t u A D B C : Nat}
    (h : HighTrace j a d t A D)
    (g : HighTrace k A D u B C) :
    HighTrace (j+k) a d (t+u) B C := by
  induction h generalizing k u B C with
  | nil =>
      simpa using g
  | @cons r d j t A D ht ih =>
      have htail := ih g
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        HighTrace.cons htail

/-- Concatenate adjacent homogeneous Far blocks into one Far block. -/
theorem FarTrace.append {j k a d t u A D B C : Nat}
    (h : FarTrace j a d t A D)
    (g : FarTrace k A D u B C) :
    FarTrace (j+k) a d (t+u) B C := by
  induction h generalizing k u B C with
  | nil =>
      simpa using g
  | @cons a d j t A D hguard ht ih =>
      have htail := ih g
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        FarTrace.cons hguard htail

/-- Two consecutive High blocks in a weighted block trace can always be
    replaced by their single concatenation. -/
theorem HFBlockTrace.merge_high_high {j k n t u v a d A D E F B C : Nat}
    (hj : 0<j) (hk : 0<k)
    (h : HighTrace j a d t A D)
    (g : HighTrace k A D u E F)
    (rest : HFBlockTrace n v E F B C) :
    HFBlockTrace (j+k+n) (t+u+v) a d B C := by
  have hmerge := HighTrace.append h g
  exact HFBlockTrace.high (by omega) hmerge rest

/-- Two consecutive Far blocks in a weighted block trace can always be
    replaced by their single concatenation. -/
theorem HFBlockTrace.merge_far_far {j k n t u v a d A D E F B C : Nat}
    (hj : 0<j) (hk : 0<k)
    (h : FarTrace j a d t A D)
    (g : FarTrace k A D u E F)
    (rest : HFBlockTrace n v E F B C) :
    HFBlockTrace (j+k+n) (t+u+v) a d B C := by
  have hmerge := FarTrace.append h g
  exact HFBlockTrace.far (by omega) hmerge rest

#print axioms HighTrace.append
#print axioms FarTrace.append
#print axioms HFBlockTrace.merge_high_high
#print axioms HFBlockTrace.merge_far_far

end BB6.Agent2F321BlockMerge
