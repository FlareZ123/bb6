import AppendHazard

namespace Agent27.G16.AppendCharge

/-- Extinction, not merely first-six, is exactly controlled by the
same scalar. No safety or GoodWord hypothesis is needed once the
shorter prefix has a least empty depth. -/
theorem append_empty_iff_charge (w : List Nat) (a D j : Nat)
    (hd : LeastEmpty w D) :
    liftN j (w++[a+2])=[] ↔
      D≤j ∧ ¬ 2^j ∣ a+weighted (charges D w) := by
  by_cases hj : D≤j
  · have he := empty_stays w D j hd.1 hj
    rw [←weighted_stops w D j hd.1 hj,liftN_append]
    cases h : evalCharges (charges j w) a with
    | none =>
      have hn : ¬ 2^j ∣ a+weighted (charges j w) := by
        intro hdiv
        obtain ⟨t,ht⟩ := hdiv
        have hh := (evalCharges_some_iff (charges j w) a t).mpr
          (by simpa [charges_length] using ht)
        rw [h] at hh
        contradiction
      simp [hj,he,hn]
    | some t =>
      have hdiv : 2^j ∣ a+weighted (charges j w) :=
        ⟨t,by simpa [charges_length] using (evalCharges_some_iff _ _ _).mp h⟩
      simp [hj,he,hdiv]
  · have hn := hd.2 j (by omega)
    rw [liftN_append]
    cases h : evalCharges (charges j w) a with
    | none => simp [hj,hn]
    | some t => simp [hj]

/-- At or above the shorter word's least empty depth, birth of an
extra group is exactly a divisibility test. This remains valid
through hypothetical earlier hits in the relaxed map. -/
theorem append_birth_iff_charge (w : List Nat) (a D j : Nat)
    (hd : LeastEmpty w D) (hj : D≤j) :
    liftN j (w++[a+2])≠[] ↔
      2^j ∣ a+weighted (charges D w) := by
  rw [ne_eq,append_empty_iff_charge w a D j hd]
  simp [hj]

/-- Appending an extra mass never decreases the least empty depth. -/
theorem append_empty_depth_mono (w : List Nat) (a D E : Nat)
    (hd : LeastEmpty w D) (he : LeastEmpty (w++[a+2]) E) : D≤E :=
  ((append_empty_iff_charge w a D E hd).mp he.1).1

#print axioms append_empty_iff_charge
#print axioms append_birth_iff_charge
#print axioms append_empty_depth_mono
end Agent27.G16.AppendCharge
