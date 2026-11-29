import Raw54SortedSubset
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.CodeCovered
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedKeys

/-- All exact keys encoded in this list have an original-machine Cover. -/
def CoveredCodes (B : Nat) (cs : List Nat) : Prop :=
  ∀ k : List (Option Transition), encodeKey k ∈ cs → Cover (WeightedBound B) (fromKey k)

theorem ofKeys {B : Nat} {ks : List (List (Option Transition))} {cs : List Nat}
    (h : ks.map encodeKey = cs) (hc : CoveredKeys B ks) : CoveredCodes B cs := by
  intro k hk
  rw [← h] at hk
  obtain ⟨l, hl, he⟩ := List.mem_map.mp hk
  rw [← encodeKey_injective he]
  exact hc l hl

theorem append {B : Nat} {xs ys : List Nat} (hx : CoveredCodes B xs)
    (hy : CoveredCodes B ys) : CoveredCodes B (xs ++ ys) := by
  intro k hk
  rcases List.mem_append.mp hk with h | h
  · exact hx k h
  · exact hy k h

theorem merge {B : Nat} {xs ys : List Nat} (hx : CoveredCodes B xs)
    (hy : CoveredCodes B ys) : CoveredCodes B (mergeN (xs.length+ys.length) xs ys) := by
  intro k hk
  exact append hx hy k (List.mem_append.mpr ((mem_mergeN _ _ _ _).mp hk))

theorem ofSorted {B : Nat} {ks : List (List (Option Transition))} {cs : List Nat}
    (h : sortedCodes ks = cs) (hc : CoveredKeys B ks) : CoveredCodes B cs := by
  intro k hk
  rw [← h] at hk
  obtain ⟨l, hl, he⟩ := List.mem_map.mp ((mem_sortedCodes _ _).mp hk)
  rw [← encodeKey_injective he]
  exact hc l hl

theorem toKeys {B : Nat} {ks : List (List (Option Transition))} {cs : List Nat}
    (h : ∀ n ∈ ks.map encodeKey, n ∈ cs) (hc : CoveredCodes B cs) : CoveredKeys B ks := by
  intro k hk
  exact hc k (h _ (List.mem_map.mpr ⟨k,hk,rfl⟩))

theorem sortedToKeys {B : Nat} {ks : List (List (Option Transition))} {cs : List Nat}
    (h : ∀ n ∈ sortedCodes ks, n ∈ cs) (hc : CoveredCodes B cs) : CoveredKeys B ks := by
  apply toKeys (cs := cs) _ hc
  intro n hn
  exact h n ((mem_sortedCodes _ _).mpr hn)

theorem consLists {B : Nat} {x : List Nat} {xs : List (List Nat)}
    (hx : CoveredCodes B x) (hs : CoveredCodes B xs.flatten) :
    CoveredCodes B (x::xs).flatten := by
  simpa only [List.flatten_cons] using append hx hs

theorem empty (B : Nat) : CoveredCodes B [] := by
  intro k hk
  simp at hk

theorem mergePassesCovered {B : Nat} (n : Nat) (xs : List (List Nat))
    (h : CoveredCodes B xs.flatten) : CoveredCodes B (mergePasses n xs) := by
  intro k hk
  exact h k ((mem_mergePasses _ _ _).mp hk)

/-- Consume a literal sorted code bank without reconstructing its full key list. -/
def includedInCodes (ks : List (List (Option Transition))) (cs : List Nat) : Bool :=
  SortedSubset.codeSubset (ks.length + cs.length) (sortedCodes ks) cs

theorem checkedSubset {B : Nat} {ks : List (List (Option Transition))} {cs : List Nat}
    (h : includedInCodes ks cs = true) (hc : CoveredCodes B cs) : CoveredKeys B ks :=
  sortedToKeys (SortedSubset.codeSubset_sound _ _ _ h) hc

#print axioms consLists
#print axioms mergePassesCovered
#print axioms checkedSubset
#print axioms ofKeys
#print axioms ofSorted
#print axioms merge
#print axioms sortedToKeys
end BB6.Agent8Raw54.CodeCovered
