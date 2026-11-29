import F368SignedGrowth
import F368OutTotal
import F368ValuationHazard

namespace F368.Grammar.SignedGrowth
open Rise (Out CertOut certifyOut)

theorem W_size (w : List Tok) : 6 * W w + 20 ≤ 5 * (gSize w : Int) := by
  induction w with
  | nil => decide
  | cons x w ih => cases x <;> simp [W,wt,gSize,tokenSize] <;> omega

theorem root_physical {n : Nat} {g : List Tok} (h : DChain n [] g) :
    24 * n + 20 ≤ 5 * gSize g := by
  have hw := root_bound h
  have hs := W_size g
  omega

/-- A complete unbounded source step. The grammar tree certifies the
    output and the four-step A-to-D transition ensures positive time. -/
theorem signed_source_step (w : List Tok) :
    (∃ n, run n (a (gTape w) blank) = none) ∨
    (∃ n g, 0 < n ∧ Out .D w g ∧
      run n (a (gTape w) blank) = some (a (gTape g) blank)) := by
  rcases certifyOut .D w with ⟨t,ht⟩ | ⟨g,t,_,ht,ho⟩
  · left
    refine ⟨4+t,?_⟩
    rw [run_add,ValuationHazard.Ablank (gTape w)]
    exact ht blank
  · right
    exact ⟨4+t,g,by omega,ho,run_comp (ValuationHazard.Ablank (gTape w)) (ht blank)⟩

/-- Successful paths can be extended to arbitrary finite return counts
    under the sole assumption that the actual source never halts. -/
theorem signed_source_path (w : List Tok)
    (hnh : ∀ n, (run n (a (gTape w) blank)).isSome = true) (k : Nat) :
    ∃ n g, 4*k ≤ n ∧ DChain k w g ∧
      run n (a (gTape w) blank) = some (a (gTape g) blank) := by
  induction k with
  | zero => exact ⟨0,w,by omega,DChain.nil w,rfl⟩
  | succ k ih =>
    obtain ⟨n,g,hn,hp,hr⟩ := ih
    have hnh' : ∀ t, (run t (a (gTape g) blank)).isSome = true := by
      intro t
      have h := hnh (n+t)
      rw [run_add,hr] at h
      exact h
    rcases certifyOut .D g with ⟨t,ht⟩ | ⟨v,t,_,ht,ho⟩
    · have h := hnh' (4+t)
      rw [run_add,ValuationHazard.Ablank (gTape g)] at h
      change (run t (entry .D g blank)).isSome = true at h
      rw [ht blank] at h
      contradiction
    · exact ⟨n+(4+t),v,by omega,DChain.snoc hp ho,
        run_comp hr (run_comp (ValuationHazard.Ablank (gTape g)) (ht blank))⟩

/-- If the actual F368 blank orbit is nonhalting, its certified grammar
    sections attain a length lower bound linear in the return count.
    No pending-run cap, fuel bound, or finite-state suffix premise. -/
theorem blank_signed_growth
    (hnh : ∀ n, (run n (a blank blank)).isSome = true) (k : Nat) :
    ∃ n g, 11+4*k ≤ n ∧ 24*k+20 ≤ 5*gSize g ∧
      run n (a blank blank) = some (a (gTape g) blank) := by
  have hstart : run 11 (a blank blank) = some (a (gTape []) blank) :=
    run_comp (ValuationHazard.Ablank blank) (ValuationHazard.blankReturn blank)
  have hnh' : ∀ n, (run n (a (gTape []) blank)).isSome = true := by
    intro n
    have h := hnh (11+n)
    rw [run_add,hstart] at h
    exact h
  obtain ⟨n,g,hn,hp,hr⟩ := signed_source_path [] hnh' k
  exact ⟨11+n,g,by omega,root_physical hp,run_comp hstart hr⟩

#print axioms root_physical
#print axioms signed_source_step
#print axioms blank_signed_growth
end F368.Grammar.SignedGrowth
