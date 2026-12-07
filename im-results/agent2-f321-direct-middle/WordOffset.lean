import WordEncoding
namespace BB6.Agent2F321WordAffine

/-- A stable potential on every Far-leading word. In particular the
large affine offset is never more than two units after division by p. -/
theorem potential_advance (c : Coeff) (l : Letter)
    (hs : 6≤c.cost) (hf : c.offset≤0)
    (hp : c.cost+2≤c.offset+2*c.p) :
    6≤(advance c l).cost ∧ (advance c l).offset≤0 ∧
      (advance c l).cost+2≤(advance c l).offset+2*(advance c l).p := by
  cases l <;> simp only [advance] <;> omega

theorem potential_fold (w : List Letter) (c : Coeff)
    (hs : 6≤c.cost) (hf : c.offset≤0)
    (hp : c.cost+2≤c.offset+2*c.p) :
    6≤(w.foldl advance c).cost ∧ (w.foldl advance c).offset≤0 ∧
      (w.foldl advance c).cost+2≤(w.foldl advance c).offset+2*(w.foldl advance c).p := by
  induction w generalizing c with
  | nil => exact ⟨hs,hf,hp⟩
  | cons l w ih =>
    rw [List.foldl_cons]
    obtain ⟨h1,h2,h3⟩ := potential_advance c l hs hf hp
    exact ih _ h1 h2 h3

theorem far_offset (w : List Letter) :
    let c := coeffs (.far::w)
    6≤c.cost ∧ c.offset≤0 ∧ c.cost+2≤c.offset+2*c.p := by
  exact potential_fold w (advance initial .far) (by decide) (by decide) (by decide)

/-- The homogeneous inverse with the exact low target removed pins down
the actual initial first counter within two units. No word-length bound. -/
theorem far_inverse_interval {w : List Letter} {x C P U V L : Int}
    (hr : run (.far::w) (x,C*P)=(U,V))
    (ht : 7*U+L=16*P) :
    let c := coeffs (.far::w)
    let N := (16+7*c.q*C)*P-L
    N≤7*c.p*x ∧ 7*c.p*(x-2)<N := by
  dsimp only
  let c := coeffs (.far::w)
  have he := congrArg Prod.fst ((run_formula (.far::w) x (C*P)).symm.trans hr)
  change c.p*x-c.q*(C*P)+c.offset=U at he
  have hh := congrArg (7*·) he
  obtain ⟨hs,hf,hp⟩ := far_offset w
  change 6≤c.cost at hs
  change c.offset≤0 at hf
  change c.cost+2≤c.offset+2*c.p at hp
  change (16+7*c.q*C)*P-L≤7*c.p*x ∧
      7*c.p*(x-2)<(16+7*c.q*C)*P-L
  simp only [Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc] at hh ⊢
  rw [show c.p*2=2*c.p by ac_rfl]
  omega

#print axioms potential_advance
#print axioms far_offset
#print axioms far_inverse_interval
end BB6.Agent2F321WordAffine
