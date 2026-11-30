import ValuationWordFuel
namespace BB6.Agent46NeedleCubic

/-- The arithmetic edge relation, written in the exact form used by the source bridge. -/
def Edge (b c : Nat) : Prop := ∃ q v : Nat, b=2^v*(2*q+3) ∧ c=b+v+3*(q+1)

theorem edge_prefix_wordFuel (N r : Nat) (b : Nat → Nat) (hr : 0<r)
    (hprefix : ∀ i, i<N → Edge (b i) (b (i+1))) (hroot : 1≤b 0) :
    N<wordFuel (b N) r := by
  classical
  let q (i : Nat) : Nat := if hi : i<N then Classical.choose (hprefix i hi) else 0
  let v (i : Nat) : Nat := if hi : i<N then Classical.choose (Classical.choose_spec (hprefix i hi)) else 0
  let u (i : Nat) : Nat := 2*q i+3
  let g (i : Nat) : Nat := v i+3*(q i+1)
  have hs : ∀ i, i<N → b i=2^(v i)*u i ∧ b (i+1)=b i+g i := by
    intro i hi
    dsimp [q,v,u,g]
    simp only [dif_pos hi]
    have h := Classical.choose_spec (Classical.choose_spec (hprefix i hi))
    exact ⟨h.1, by omega⟩
  apply wordFuel_bound N r b v u g hr (fun i hi => (hs i hi).1) _ _ (fun i hi => (hs i hi).2) hroot
  · intro i hi
    dsimp [g,u]
    omega
  · intro i hi
    dsimp [u]
    omega

#print axioms edge_prefix_wordFuel
end BB6.Agent46NeedleCubic
