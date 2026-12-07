import F22P110EntryData
import F22P110CycleData

namespace BB6.Agent10F22P110Cycle
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.Agent10F22P110Macro
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Inv (z : Z0) : Prop := ZEq z (cfg 0 seed) ∨ ∃ n, ZEq z (cfg n cyclic)

theorem entry_inv : Inv (B [] [true,false,false,false,true]) := Or.inl (z_refl _)

theorem cycle_growth (n : Nat) (z : Z0) (hz : ZEq z (cfg n cyclic)) :
    ∃ t z', 289 ≤ t ∧ run0 parent t z = some z' ∧ ZEq z' (cfg (n+228) cyclic) := by
  have hs := iterate_shift 289 0 228 cyclic cyclic cycle_checked n
  rw [Nat.add_zero] at hs
  exact iterate_sound 289 n (n+228) cyclic cyclic hs z hz

theorem progress (z : Z0) (hz : Inv z) :
    ∃ k z', 0<k ∧ run0 parent k z = some z' ∧ Inv z' := by
  rcases hz with h | ⟨n,h⟩
  · obtain ⟨t,z',ht,hr,he⟩ := iterate_sound 290 0 221 seed cyclic entry_checked z h
    exact ⟨t,z',by omega,hr,Or.inr ⟨221,he⟩⟩
  · obtain ⟨t,z',ht,hr,he⟩ := cycle_growth n z h
    exact ⟨t,z',by omega,hr,Or.inr ⟨n+228,he⟩⟩

theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section parent Inv 11 _
    BB6.Agent10F22P110Macro.entry entry_inv progress m hm

theorem cover (B : Nat) : Cover (WeightedBound B) parent := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never m hm)

#print axioms cycle_growth
#print axioms never
#print axioms cover
end BB6.Agent10F22P110Cycle
