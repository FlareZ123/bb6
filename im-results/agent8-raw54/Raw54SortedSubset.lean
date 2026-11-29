import Raw54SortedKeys

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent8Raw54.SortedSubset
open BB6Coverage BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedKeys

/-- Linear traversal of two code lists. Equality consumes only the left
    element, so repeated keys in the requested list need no multiplicity
    hypothesis on the available list. Soundness holds even on unsorted inputs. -/
def codeSubset : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | 0, _::_, _ => false
  | _+1, _::_, [] => false
  | n+1, x::xs, y::ys =>
    if x = y then codeSubset n xs (y::ys)
    else if y < x then codeSubset n (x::xs) ys
    else false

theorem codeSubset_sound (n : Nat) (xs ys : List Nat)
    (h : codeSubset n xs ys = true) :
    ∀ a ∈ xs, a ∈ ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => simp [codeSubset] at h
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases ys with
      | nil => simp [codeSubset] at h
      | cons y ys =>
        simp only [codeSubset] at h
        split at h
        next he =>
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact List.mem_cons.mpr (Or.inl he)
          · exact ih xs (y::ys) h a ha
        next hn =>
          split at h
          next hl =>
            intro a ha
            exact List.mem_cons.mpr (Or.inr (ih (x::xs) ys h a ha))
          next => contradiction

def includedSorted (xs ys : List (List (Option Transition))) : Bool :=
  codeSubset (xs.length + ys.length) (sortedCodes xs) (sortedCodes ys)

theorem includedSorted_sound {xs ys : List (List (Option Transition))}
    (h : includedSorted xs ys = true) : ∀ k ∈ xs, k ∈ ys := by
  intro k hk
  have ha : encodeKey k ∈ sortedCodes xs :=
    (mem_sortedCodes _ _).mpr (List.mem_map.mpr ⟨k, hk, rfl⟩)
  have hb := codeSubset_sound _ _ _ h _ ha
  obtain ⟨l, hl, he⟩ := List.mem_map.mp ((mem_sortedCodes _ _).mp hb)
  rw [encodeKey_injective he] at hl
  exact hl

theorem checkedSortedSubset {B : Nat} {xs ys : List (List (Option Transition))}
    (h : includedSorted xs ys = true) (c : CoveredKeys B ys) : CoveredKeys B xs :=
  subsetCovered (includedSorted_sound h) c

#print axioms codeSubset_sound
#print axioms includedSorted_sound
#print axioms checkedSortedSubset
end BB6.Agent8Raw54.SortedSubset
