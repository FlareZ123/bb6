import Raw40E1Eighteen
import Raw40E1Shard07

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BB6.Agent42Raw40A0REE1Parent
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
open BB6.Agent47PartialAudit BB6.Agent47CanonicalFrontier
open BB6.Agent19CanonicalPartial BB6.Agent50TNFPilot
open BB6.Agent42Raw40E1EighteenCount

def p : PartialMachine := a0RE
def tree : PartialAudit := BB6.Agent19Raw40.a0RE
def residual := canonicalResiduals p 5 tree
def roster := closed ++ BB6.Agent42Raw40E1Shard07.roster

theorem root : p initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem nohalt : weightedTNFNoAssignedHalt p := by
  intro s; rcases s with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide

theorem supported : TNFSupport p 5 := supportOK_sound _ _ (by decide)
theorem checked : canonicalCheck 16790 p 5 tree = true := by decide
theorem count : residual.length = 19 := by decide
theorem partition : residual.all (fun e => roster.any (equalTable e.2)) = true := by decide

theorem children : ∀ q ∈ roster, ∀ m, TNFQuotientCompatible q m → WeightedBound 16790 m := by
  intro q hq m hm
  rcases List.mem_append.mp hq with h | h
  · intro n d hn hd
    exact Nat.le_trans (BB6.Agent42Raw40E1Eighteen.all_quotient q h m hm n d hn hd) (by decide)
  · exact BB6.Agent42Raw40E1Shard07.all_quotient q h m hm

theorem all_quotient : ∀ m, TNFQuotientCompatible p m → WeightedBound 16790 m := by
  intro m hm
  rcases canonicalSound 16790 p 5 tree (by decide) supported root nohalt checked m hm with hb | ⟨e,he,hq⟩
  · exact hb
  · have hh := List.all_eq_true.mp partition e he
    obtain ⟨q,hq',heq⟩ := List.any_eq_true.mp hh
    have eq := equalTable_sound _ _ heq
    exact children q hq' m (eq ▸ hq)

theorem all : ∀ m, compatible p m → WeightedBound 16790 m := by
  intro m hm
  exact all_quotient m (compatible_quotient hm)

#print axioms count
#print axioms partition
#print axioms all_quotient
#print axioms all
end BB6.Agent42Raw40A0REE1Parent
