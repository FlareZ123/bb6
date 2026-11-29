import F368BlockScan
namespace F368

/-! Polynomial encoding over F₂: a natural number encodes its coefficients,
    bit i being the coefficient of z^i.  A leading sentinel 1 records the
    length of a possibly zero-leading block word. -/
def polyValue (n : Nat) (w : List Bool) : Nat :=
  w.foldl (fun n b => (n <<< 1) ^^^ b.toNat) n

def polyWord (w : List Bool) : Nat := polyValue 1 w

def mulX (n : Nat) : Nat := n ^^^ (n <<< 1)

theorem mulX_xor (a b : Nat) : mulX (a ^^^ b) = mulX a ^^^ mulX b := by
  simp only [mulX,Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem mulX_shift (a k : Nat) : mulX (a <<< k) = (mulX a) <<< k := by
  simp only [mulX,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add]
  rw [Nat.add_comm k 1]

theorem polyValue_append (n : Nat) (u v : List Bool) :
    polyValue n (u++v) = polyValue (polyValue n u) v := by simp [polyValue,List.foldl_append]

theorem polyValue_cons (n : Nat) (b : Bool) (w : List Bool) :
    polyValue n (b::w) = polyValue ((n <<< 1) ^^^ b.toNat) w := rfl

theorem polyValue_affine (n : Nat) (w : List Bool) :
    polyValue n w = (n <<< w.length) ^^^ polyValue 0 w := by
  induction w generalizing n with
  | nil => simp [polyValue]
  | cons b w ih =>
    rw [polyValue_cons,polyValue_cons,ih ((n <<< 1) ^^^ b.toNat),ih ((0 <<< 1) ^^^ b.toNat)]
    simp only [List.length_cons,Nat.zero_shiftLeft,Nat.zero_xor,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add]
    rw [Nat.add_comm 1 w.length]
    exact Nat.xor_assoc ..

theorem polyWord_append (u v : List Bool) :
    polyWord (u++v) = (polyWord u <<< v.length) ^^^ polyValue 0 v := by
  rw [polyWord,polyValue_append,polyValue_affine]
  rfl

theorem blockScan_append (p : Bool) (u v : List Bool) :
    blockScan p (u++v) =
      let a := blockScan p u
      let b := blockScan a.phase v
      ⟨b.phase,a.out++b.out,a.ticks+b.ticks⟩ := by
  induction u generalizing p with
  | nil => simp [blockScan]
  | cons b u ih => simp [blockScan,ih,List.append_assoc,Nat.add_assoc]

theorem snocInduction {α : Type} {P : List α → Prop}
    (h0 : P []) (h : ∀ w b, P w → P (w++[b])) (w : List α) : P w := by
  have aux : ∀ v : List α, P v.reverse := by
    intro v
    induction v with
    | nil => exact h0
    | cons b v ih => simpa using h v.reverse b ih
  simpa using aux w.reverse

theorem xor_three (n : Nat) : (n ^^^ 2) ^^^ 3 = n ^^^ 1 := by
  rw [Nat.xor_assoc]
  rfl

theorem xor_one_three (n : Nat) : n ^^^ 1 ^^^ 3 = n ^^^ 2 := by
  rw [Nat.xor_assoc]
  rfl

/-- The exact block scanner is an affine polynomial division by 1+z.
    This is the source-linked identity, proved for every finite block word. -/
theorem blockScan_polynomial (w : List Bool) :
    mulX (polyWord (blockScan false w).out) =
      if (blockScan false w).phase then polyWord w else (polyWord w <<< 1) ^^^ 1 := by
  induction w using snocInduction with
  | h0 => rfl
  | h w b ih =>
    rw [blockScan_append]
    rcases hs : blockScan false w with ⟨p,o,t⟩
    rw [hs] at ih
    cases p <;> cases b
    · change mulX (polyWord o) = (polyWord w <<< 1) ^^^ 1 at ih
      change mulX (polyWord (o++[true])) = (polyWord (w++[false]) <<< 1) ^^^ 1
      rw [polyWord_append,polyWord_append]
      change mulX ((polyWord o <<< 1) ^^^ 1) = (((polyWord w <<< 1) ^^^ 0) <<< 1) ^^^ 1
      rw [Nat.xor_zero]
      rw [mulX_xor,mulX_shift,ih,Nat.shiftLeft_xor_distrib]
      change ((polyWord w <<< 1) <<< 1) ^^^ 2 ^^^ 3 = _
      exact xor_three _
    · change mulX (polyWord o) = (polyWord w <<< 1) ^^^ 1 at ih
      change mulX (polyWord (o++[])) = polyWord (w++[true])
      rw [List.append_nil,polyWord_append]
      exact ih
    · change mulX (polyWord o) = polyWord w at ih
      change mulX (polyWord (o++[false])) = polyWord (w++[false])
      rw [polyWord_append,polyWord_append]
      change mulX ((polyWord o <<< 1) ^^^ 0) = (polyWord w <<< 1) ^^^ 0
      rw [Nat.xor_zero,Nat.xor_zero,mulX_shift,ih]
    · change mulX (polyWord o) = polyWord w at ih
      change mulX (polyWord (o++[false,true])) = (polyWord (w++[true]) <<< 1) ^^^ 1
      rw [polyWord_append,polyWord_append]
      change mulX ((polyWord o <<< 2) ^^^ 1) = (((polyWord w <<< 1) ^^^ 1) <<< 1) ^^^ 1
      rw [mulX_xor,mulX_shift,ih,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add]
      change (polyWord w <<< 2) ^^^ 3 = (polyWord w <<< 2) ^^^ 2 ^^^ 1
      rw [Nat.xor_assoc]
      rfl

#print axioms blockScan_polynomial
end F368
