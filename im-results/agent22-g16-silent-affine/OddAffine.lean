import ModFive

/-!
Exact affine certificate for a carry-free output word in the G16 model.
This imports Agent27's arithmetic translation of the pinned Rocq Spec.v.
The raw-TM source transport is external and is not claimed here.
-/
namespace Agent22.G16
open Agent27.G16

def oddSummary : List Signal → Nat × Nat
  | [] => (1, 0)
  | .quiet :: w => oddSummary w
  | .add a :: w => ((oddSummary w).1, a + (oddSummary w).2)
  | .carry c :: w => (2 * (oddSummary w).1, c + 7 + 2 * (oddSummary w).2)

theorem oddSummary_pos (w : List Signal) : 0 < (oddSummary w).1 := by
  induction w with
  | nil => decide
  | cons e w ih =>
    cases e <;> simp [oddSummary] <;> omega

theorem free_cons (e : Signal) (w : List Signal) :
    CarryFree (e :: w) ↔ isCarry e = false ∧ CarryFree w := by
  constructor
  · intro h
    exact ⟨h e (by simp), fun a ha => h a (by simp [ha])⟩
  · rintro ⟨he,hw⟩ a ha
    simp only [List.mem_cons] at ha
    rcases ha with h | h
    · subst a
      exact he
    · exact hw a h

theorem odd_forward_certificate (x : Nat) (w : List Signal)
    (hx : 2 ≤ x) (h : CarryFree (runOrd x w).2) :
    (oddSummary w).1 * (runOrd x w).1 = x + (oddSummary w).2 := by
  induction w generalizing x with
  | nil => simp [oddSummary, runOrd]
  | cons e w ih =>
    cases e with
    | quiet =>
      have h' : CarryFree (.quiet :: (runOrd x w).2) := by
        simpa [runOrd, ordinary] using h
      simpa [runOrd, ordinary, oddSummary] using ih x hx ((free_cons _ _).mp h').2
    | add a =>
      have h' : CarryFree (.quiet :: (runOrd (x+a) w).2) := by
        simpa [runOrd, ordinary] using h
      simpa [runOrd, ordinary, oddSummary, Nat.add_assoc] using
        ih (x+a) (by omega) ((free_cons _ _).mp h').2
    | carry c =>
      by_cases he : (x+c-2)%2 = 0
      · have h' : CarryFree (.carry ((x+c-2)/2) ::
            (runOrd ((x+c-2)/2+2) w).2) := by
          simpa [runOrd, ordinary, he] using h
        have hh := ((free_cons _ _).mp h').1
        simp [isCarry] at hh
      · let y := (x+c-2+9)/2
        have hy : 2 ≤ y := by dsimp [y]; omega
        have hy2 : 2*y = x+c+7 := by dsimp [y]; omega
        have h' : CarryFree (.add ((x+c-2+3)/2) :: (runOrd y w).2) := by
          simpa [runOrd, ordinary, he, y] using h
        have ht := ih y hy ((free_cons _ _).mp h').2
        simp only [oddSummary, runOrd, ordinary, if_neg he]
        change 2 * (oddSummary w).1 * (runOrd y w).1 =
          x + (c + 7 + 2 * (oddSummary w).2)
        rw [Nat.mul_assoc, ht]
        omega

theorem odd_backward_certificate (x : Nat) (w : List Signal)
    (hx : 2 ≤ x) (k : Nat)
    (h : (oddSummary w).1 * k = x + (oddSummary w).2) :
    CarryFree (runOrd x w).2 := by
  induction w generalizing x with
  | nil =>
    intro e he
    simp [runOrd] at he
  | cons e w ih =>
    cases e with
    | quiet =>
      have ht := ih x hx (by simpa [oddSummary] using h)
      have hh : CarryFree (.quiet :: (runOrd x w).2) :=
        (free_cons _ _).mpr ⟨rfl, ht⟩
      simpa [runOrd, ordinary] using hh
    | add a =>
      have ht := ih (x+a) (by omega)
        (by simpa [oddSummary, Nat.add_assoc] using h)
      have hh : CarryFree (.quiet :: (runOrd (x+a) w).2) :=
        (free_cons _ _).mpr ⟨rfl, ht⟩
      simpa [runOrd, ordinary] using hh
    | carry c =>
      have hh : 2 * ((oddSummary w).1 * k) =
          x + (c+7+2*(oddSummary w).2) := by
        simpa [oddSummary, Nat.mul_assoc] using h
      have he : (x+c-2)%2 ≠ 0 := by omega
      let y := (x+c-2+9)/2
      have hy : 2 ≤ y := by dsimp [y]; omega
      have hy2 : 2*y = x+c+7 := by dsimp [y]; omega
      have ht : (oddSummary w).1 * k = y + (oddSummary w).2 := by omega
      have hfree := ih y hy ht
      have ho : CarryFree (.add ((x+c-2+3)/2) :: (runOrd y w).2) :=
        (free_cons _ _).mpr ⟨rfl, hfree⟩
      simpa [runOrd, ordinary, he, y] using ho

theorem odd_divisibility_certificate (x : Nat) (w : List Signal)
    (hx : 2 ≤ x) :
    CarryFree (runOrd x w).2 ↔ (oddSummary w).1 ∣ x + (oddSummary w).2 := by
  constructor
  · intro h
    exact ⟨(runOrd x w).1, (odd_forward_certificate x w hx h).symm⟩
  · rintro ⟨k,hk⟩
    exact odd_backward_certificate x w hx k hk.symm

theorem odd_fixed_certificate (x : Nat) (w : List Signal)
    (hx : 2 ≤ x) :
    CarryFree (runOrd x w).2 ∧ (runOrd x w).1 = x ↔
      (oddSummary w).1 * x = x + (oddSummary w).2 := by
  constructor
  · rintro ⟨hf,he⟩
    simpa [he] using odd_forward_certificate x w hx hf
  · intro h
    have hf := odd_backward_certificate x w hx x h
    have he := odd_forward_certificate x w hx hf
    exact ⟨hf, Nat.eq_of_mul_eq_mul_left (oddSummary_pos w) (he.trans h.symm)⟩

theorem odd_periodic_trap_certificate (x : Nat) (w : List Signal)
    (hx : 2 ≤ x) (h : (oddSummary w).1 * x = x + (oddSummary w).2)
    (s : List Nat) (n : Nat) :
    traceTop s (runOrd x (repeatWord w n)).2 =
      List.replicate (repeatWord (runOrd x w).2 n).length none := by
  have hh := (odd_fixed_certificate x w hx).mpr h
  have hr : runOrd x w = (x, (runOrd x w).2) := by
    exact Prod.ext hh.2 rfl
  rw [periodic_replay x w (runOrd x w).2 hr n]
  exact traceTop_free s _ (repeat_free _ hh.1 n)

end Agent22.G16

#print axioms Agent22.G16.odd_forward_certificate
#print axioms Agent22.G16.odd_backward_certificate
#print axioms Agent22.G16.odd_divisibility_certificate
#print axioms Agent22.G16.odd_fixed_certificate
#print axioms Agent22.G16.odd_periodic_trap_certificate
