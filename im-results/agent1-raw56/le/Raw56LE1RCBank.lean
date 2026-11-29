import Raw56LE1RCPartialFrontier
import FourHoleResidualRoster

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE1RCBank
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47CanonicalFrontier
open BB6.Agent31FourHoleRoster

abbrev Entry (B : Nat) := {q : PartialMachine // ∀ m, TNFQuotientCompatible q m → WeightedBound B m}

def nonhalt (B : Nat) (q : PartialMachine)
    (hr : q initialSlot = some (some ⟨true,true,1⟩))
    (hn : ∀ m, compatible q m → NeverHalts m) : Entry B :=
  ⟨q, fun m hq => quotientSafe hr (fun m' h => weighted_never B m' (hn m' h)) m hq⟩

def widen {B C : Nat} (h : B ≤ C) (e : Entry B) : Entry C :=
  ⟨e.val, fun m hm k d hk hd => Nat.le_trans (e.property m hm k d hk hd) h⟩

def covered (B : Nat) (bank : List (Entry B)) : Bool :=
  BB6.Agent11Raw56.LE1RCPartial.remaining.all
    (fun e => bank.any (fun q => sameTable e.2 q.val))

theorem all_quotient {B : Nat} (hB : 40000 ≤ B) (bank : List (Entry B))
    (hc : covered B bank = true) (m : Machine)
    (hm : TNFQuotientCompatible BB6.Agent11Raw56.LE1RCPartial.p m) : WeightedBound B m := by
  rcases BB6.Agent11Raw56.LE1RCPartial.sound m hm with hb | ⟨e,he,hq⟩
  · exact fun k d hk hd => Nat.le_trans (hb k d hk hd) hB
  · have ha := List.all_eq_true.mp hc e he
    obtain ⟨q,_,heq⟩ := List.any_eq_true.mp ha
    exact q.property m (sameTable_sound heq ▸ hq)

theorem cover {B : Nat} (hB : 40000 ≤ B) (bank : List (Entry B))
    (hc : covered B bank = true) : Cover (WeightedBound B) BB6.Agent11Raw56.LE1RCPartial.p :=
  .leaf _ (fun m hm => all_quotient hB bank hc m (compatible_quotient hm))

#print axioms nonhalt
#print axioms all_quotient
#print axioms cover
end BB6.Agent11Raw56.LE1RCBank
