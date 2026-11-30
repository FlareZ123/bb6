import CarryStream

namespace Agent27.G16

def NonhitP (p : Nat) : Prop := ∀ k : Nat, p+2 ≠ 2^k

def Valid : List Nat → Prop
  | [] => False
  | [a] => 1 ≤ a
  | a::b::xs => 2 ≤ a ∧ Valid (b::xs)

theorem nonhit_positive (p : Nat) (h : NonhitP p) : 1 ≤ p := by
  have h1 := h 1
  simp at h1
  omega

theorem nonhit_half (p : Nat) (hp : NonhitP p) (he : p%2=0) :
    NonhitP (p/2-1) := by
  have hpos := nonhit_positive p hp
  intro k hk
  apply hp (k+1)
  rw [Nat.pow_succ]
  omega

theorem valid_cons (x : Nat) (xs : List Nat) (hx : 2≤x)
    (h : Valid xs) : Valid (x::xs) := by
  cases xs with
  | nil => exact False.elim h
  | cons a ys => exact ⟨hx,h⟩

-- On a nonhit, the supplied fuel is sufficient, and the top expansion
-- adds exactly four to P while preserving valid positive stack digits.
theorem top_valid_mass (fuel p : Nat) (hf : p≤fuel) (hp : NonhitP p) :
    Valid (top fuel p) ∧ (top fuel p).sum=p+4 := by
  induction fuel generalizing p with
  | zero =>
    have hpos := nonhit_positive p hp
    omega
  | succ f ih =>
    have hpos := nonhit_positive p hp
    by_cases he : p%2=0
    · have h := ih (p/2-1) (by omega) (nonhit_half p hp he)
      simp only [top,if_pos he,List.sum_cons]
      exact ⟨valid_cons _ _ (by omega) h.1, by omega⟩
    · simp [top,he,Valid] <;> omega

def CarrySafe (r : Nat) (xs : List Nat) : Prop :=
  ∀ P : Nat, carryPSource r xs = some P → NonhitP P

theorem carry_valid_mass (xs : List Nat) (r : Nat) (hv : Valid xs)
    (hs : CarrySafe r xs) :
    Valid (carrySource r xs) ∧ (carrySource r xs).sum=r+xs.sum+6 := by
  induction xs generalizing r with
  | nil => exact False.elim hv
  | cons a ys ih =>
    cases ys with
    | nil =>
      have ha : 1≤a := hv
      by_cases he : r%2=0
      · have hp : NonhitP (a+r/2) := hs (a+r/2) (by simp [carryPSource,he])
        have ht := top_valid_mass (a+r/2) (a+r/2) (Nat.le_refl _) hp
        simp only [carrySource,if_pos he,List.sum_cons,List.sum_nil]
        exact ⟨valid_cons _ _ (by omega) ht.1,by omega⟩
      · simp [carrySource,he,Valid] <;> omega
    | cons b zs =>
      have ha : 2≤a ∧ Valid (b::zs) := hv
      by_cases he : r%2=0
      · have hsafe : CarrySafe (a+r/2-2) (b::zs) := by
          intro P h
          apply hs P
          simpa [carryPSource,he] using h
        have ht := ih (a+r/2-2) ha.2 hsafe
        simp only [carrySource,if_pos he,List.sum_cons]
        exact ⟨valid_cons _ _ (by omega) ht.1,by
          simp only [List.sum_cons] at ht
          omega⟩
      · simp only [carrySource,if_neg he,List.sum_cons]
        exact ⟨valid_cons _ _ (by omega) (valid_cons _ _ (by omega) ha.2),by omega⟩

def Safe (s : List Nat) : Prop :=
  ∀ P : Nat, sourceTopP s=some P → NonhitP P

theorem source_valid_mass (a b : Nat) (xs : List Nat)
    (hv : Valid (a::b::xs)) (hs : Safe (a::b::xs)) :
    Valid (sourceStep (a::b::xs)) ∧
      (sourceStep (a::b::xs)).sum=(a::b::xs).sum+8 := by
  have ha : 2≤a ∧ Valid (b::xs) := hv
  have hsafe : CarrySafe (a+2) (b::xs) := by
    intro P h
    apply hs P
    exact h
  have h := carry_valid_mass (b::xs) (a+2) ha.2 hsafe
  exact ⟨h.1, by
    simp only [sourceStep,List.sum_cons] at *
    omega⟩

theorem carry_length_ge_two (xs : List Nat) (r : Nat) (hv : Valid xs)
    (hs : CarrySafe r xs) : 2≤(carrySource r xs).length := by
  cases xs with
  | nil => exact False.elim hv
  | cons a ys =>
    cases ys with
    | nil =>
      by_cases he : r%2=0
      · have hp : NonhitP (a+r/2) := hs _ (by simp [carryPSource,he])
        have ht := (top_valid_mass (a+r/2) (a+r/2) (Nat.le_refl _) hp).1
        have hne : 1≤(top (a+r/2) (a+r/2)).length := by
          cases h : top (a+r/2) (a+r/2) with
          | nil => rw [h] at ht; exact False.elim ht
          | cons c ws => simp
        simp [carrySource,he]
        omega
      · simp [carrySource,he]
    | cons b zs =>
      by_cases he : r%2=0
      · have hsafe : CarrySafe (a+r/2-2) (b::zs) := by
          intro P h
          exact hs P (by simpa [carryPSource,he] using h)
        have hv' : 2≤a ∧ Valid (b::zs) := hv
        have ht := (carry_valid_mass (b::zs) (a+r/2-2) hv'.2 hsafe).1
        have hne : 1≤(carrySource (a+r/2-2) (b::zs)).length := by
          cases h : carrySource (a+r/2-2) (b::zs) with
          | nil => rw [h] at ht; exact False.elim ht
          | cons c ws => simp
        simp [carrySource,he]
        omega
      · simp [carrySource,he]

def sourceOrbit : Nat → List Nat
  | 0 => [9,10]
  | n+1 => sourceStep (sourceOrbit n)

theorem orbit_valid_mass (n : Nat) (hs : ∀ i<n, Safe (sourceOrbit i)) :
    Valid (sourceOrbit n) ∧ 2≤(sourceOrbit n).length ∧
      (sourceOrbit n).sum=19+8*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hi := ih (by intro i h; exact hs i (by omega))
    have hsafe := hs n (by omega)
    cases h : sourceOrbit n with
    | nil => rw [h] at hi; simp at hi
    | cons a ys =>
      cases ys with
      | nil => rw [h] at hi; simp at hi
      | cons b xs =>
        have hv : Valid (a::b::xs) := h ▸ hi.1
        have hsf : Safe (a::b::xs) := h ▸ hsafe
        have hm := source_valid_mass a b xs hv hsf
        have hc : CarrySafe (a+2) (b::xs) := by
          intro P hp
          exact hsf P hp
        have hb : 2≤a ∧ Valid (b::xs) := hv
        have hl := carry_length_ge_two (b::xs) (a+2) hb.2 hc
        simp only [sourceOrbit,h]
        refine ⟨hm.1,hl,?_⟩
        have hsum := hi.2.2
        rw [h] at hsum
        omega

end Agent27.G16

#print axioms Agent27.G16.top_valid_mass
#print axioms Agent27.G16.carry_valid_mass
#print axioms Agent27.G16.source_valid_mass
#print axioms Agent27.G16.orbit_valid_mass
