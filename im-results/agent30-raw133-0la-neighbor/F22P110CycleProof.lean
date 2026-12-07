import F22P110CycleData

namespace BB6.Agent10F22P110Cycle
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.TernaryCounter BB6.BinaryGrowth
open BB6.Agent10F22P110Macro
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The guarded 289-return prefix reaches the first translated-cycle
configuration, with 221 outer 101 blocks. -/
theorem prefix_live : Live parent (cfg 1 startWord) (cfg 221 cycleWord) := by
  have h : Live parent (cfg 1 startWord)
      (cfg (1+growth prefixRows) (finalWord startWord prefixRows)) :=
    chain_live startWord _ _ prefixChecked 1
  simpa only [prefixGrowth,prefixFinal] using h

/-- Every cycle traversal preserves the exact 48-bit core and adds
228 copies of 101 on the left, for arbitrary initial block count. -/
theorem translated_cycle (n : Nat) :
    Live parent (cfg n cycleWord) (cfg (n+228) cycleWord) := by
  have h : Live parent (cfg n cycleWord)
      (cfg (n+growth cycleRows) (finalWord cycleWord cycleRows)) :=
    chain_live cycleWord _ _ cycleChecked n
  simpa only [cycleGrowth,cycleFinal] using h

def Inv (z : Z0) : Prop := ∃ n, ZEq z (cfg n cycleWord)

theorem progress (z : Z0) (h : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z = some z' ∧ Inv z' := by
  obtain ⟨n,he⟩ := h
  obtain ⟨k,w,hk,hw,hw'⟩ := live_source parent (translated_cycle n) (z_symm he)
  exact ⟨k,w,hk,hw,n+228,hw'⟩

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m := by
  obtain ⟨k,z,hk,hz,he⟩ := prefix_live
  have hentry := join0 entryExact hz
  exact BB6.Agent10F02Correlated.never_of_section parent Inv (26+k) z
    hentry ⟨221,he⟩ progress m hm

theorem cover (bound : Nat) : Cover (WeightedBound bound) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never bound m (never m hm)

#print axioms prefix_live
#print axioms translated_cycle
#print axioms never
#print axioms cover
end BB6.Agent10F22P110Cycle
