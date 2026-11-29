import OneRECounter
import ChampionRemainingCover

namespace BB6.Agent14F0OneREParent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt

theorem ctr_eq : BB6.Agent14F0OneRE.ctr = BB6.Agent6F0.child ⟨true,true,4⟩ ⟨false,true,3⟩ := by
  funext s
  rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by
    have := q.isLt
    omega
  rcases hq with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl

theorem parent_cover (B : Nat) (hB : 12488 ≤ B) :
    Cover (WeightedBound B) (BB6.Agent6F0.parent ⟨true,true,4⟩) := by
  apply BB6.Agent48Remaining.cover_oneRE_of_RD B hB
  rw [← ctr_eq]
  exact BB6.Agent14F0OneRE.cover B

#print axioms ctr_eq
#print axioms parent_cover
end BB6.Agent14F0OneREParent
