import ScanInvariant
namespace BB6Coverage.Agent16.CounterInvariant
open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant

/-- Offset parameters encode n >= 2, k >= 1, r >= 1. The decrementing
    counter m can reach zero; G is the intermediate reset phase. -/
def good (F : Nat → Nat → Nat → Nat → Z0) (G : Nat → Nat → Nat → Z0) (z : Z0) : Prop :=
  (∃ n k m r, z = F n k m r) ∨ (∃ n k r, z = G n k r)

theorem never (p : PartialMachine) (F : Nat → Nat → Nat → Nat → Z0) (G : Nat → Nat → Nat → Z0)
    (entry n₀ k₀ m₀ r₀ : Nat)
    (first : run0 p entry ⟨0,[],[]⟩ = some (F n₀ k₀ m₀ r₀))
    (dec : ∀ n k m r, ∃ s, 0 < s ∧ run0 p s (F n k (m+1) r) = some (F (n+10) (k+2) m (r+3)))
    (zero : ∀ n k r, ∃ s, 0 < s ∧ run0 p s (F n k 0 r) = some (G (n+10) (k+1) (r+3)))
    (reset : ∀ n k r, ∃ s, 0 < s ∧ run0 p s (G n k r) = some (F (n+10) (k+2) (r+1) 2))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_invariant p (good F G) entry (F n₀ k₀ m₀ r₀) first
  · exact Or.inl ⟨n₀,k₀,m₀,r₀,rfl⟩
  · intro z hz
    rcases hz with ⟨n,k,c,r,rfl⟩ | ⟨n,k,r,rfl⟩
    · cases c with
      | zero =>
        obtain ⟨s,hs,h⟩ := zero n k r
        exact ⟨s,_,hs,Or.inr ⟨_,_,_,rfl⟩,h⟩
      | succ c =>
        obtain ⟨s,hs,h⟩ := dec n k c r
        exact ⟨s,_,hs,Or.inl ⟨_,_,_,_,rfl⟩,h⟩
    · obtain ⟨s,hs,h⟩ := reset n k r
      exact ⟨s,_,hs,Or.inl ⟨_,_,_,_,rfl⟩,h⟩
  · exact hm
#print axioms never
end BB6Coverage.Agent16.CounterInvariant
