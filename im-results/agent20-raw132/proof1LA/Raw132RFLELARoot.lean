import PackedCut
import Raw132RFLELATree0001
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent20Raw132RFLELA
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent32FastCut BB6.Agent32PackedCut BB6.Agent3PackedCycle
def codes : List Nat := [7, 24, 11, 24, 13, 24, 17, 24, 21, 24, 18, 2]
def parent : PartialMachine := FAR.fromCodes codes
theorem parent_support : TNFSupport parent 6 := by
  intro s t ht
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a
  all_goals first | (change none = some t at ht; contradiction) | (injection ht with h; subst t; constructor; decide; intro mv h; cases h; decide)
theorem parent_root : parent initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem parent_nohalt : weightedTNFNoAssignedHalt parent := by
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> decide
theorem checked_pair : check 3000 parent 6 Raw132RFLELATree0001.tree = true ∧ closedCut 6 Raw132RFLELATree0001.tree = true :=
  checkAt_sound 3000 codes 6 0 startH Raw132RFLELATree0001.tree (by decide) rfl Raw132RFLELATree0001.checked
theorem cover (m : Machine) (hm : compatible parent m) : WeightedBound 3000 m :=
  cover_of_checked 3000 parent 6 Raw132RFLELATree0001.tree (by decide) parent_support parent_root parent_nohalt checked_pair.1 checked_pair.2 m hm
#print axioms cover
end BB6.Agent20Raw132RFLELA
