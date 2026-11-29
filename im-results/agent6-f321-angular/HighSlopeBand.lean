import SourceCounter

namespace BB6.F321SlopeBand
open BB6.Agent31F321Density

/-- A finite chain of exact source high moves. -/
inductive HighPath : Nat → Nat → Nat → Nat → Prop where
  | refl (a d : Nat) : HighPath a d a d
  | step {a d A D : Nat} (guard : d + 2 ≤ a)
      (tail : HighPath (a-d-2) (2*d+3) A D) : HighPath a d A D

/-- A high-only chain is a chain of exact CounterMove transitions. -/
inductive SourcePath : Nat → Nat → Nat → Nat → Prop where
  | refl (a d : Nat) : SourcePath a d a d
  | step {a d b e A D : Nat} (move : CounterMove a d b e)
      (tail : SourcePath b e A D) : SourcePath a d A D

theorem highPath_source {a d A D : Nat} (h : HighPath a d A D) :
    SourcePath a d A D := by
  induction h with
  | refl a d => exact .refl a d
  | step guard tail ih => exact .step (.high _ _ guard) ih

/-- Starting below the upper slope 1/m, a guarded High prefix reaches the band
    1/(2m) ≤ (D+3)/(A+D+5) < 1/m, with no decrease of rank. -/
theorem high_band_fuel (m fuel a d : Nat) (hm : 1 ≤ m)
    (hu : m*(d+3) < a+d+5)
    (hf : a+d+5 ≤ 2*(m*(d+3)) + fuel) :
    ∃ A D : Nat, HighPath a d A D ∧ a+d ≤ A+D ∧
      m*(D+3) < A+D+5 ∧ A+D+5 ≤ 2*(m*(D+3)) := by
  induction fuel generalizing a d with
  | zero => exact ⟨a,d,.refl a d, Nat.le_refl _,hu, by omega⟩
  | succ fuel ih =>
    by_cases h : a+d+5 ≤ 2*(m*(d+3))
    · exact ⟨a,d,.refl a d,Nat.le_refl _,hu,h⟩
    · have hv : d+3 ≤ m*(d+3) := by
        simpa using Nat.mul_le_mul_right (d+3) hm
      have hg : d+2 ≤ a := by omega
      let b := a-d-2
      let e := 2*d+3
      have hx : b+e+5 = a+d+6 := by dsimp [b,e]; omega
      have he : e+3 = 2*(d+3) := by dsimp [e]; omega
      have hp : m*(e+3) = 2*(m*(d+3)) := by
        rw [he]
        ac_rfl
      have hnext : m*(e+3) < b+e+5 := by rw [hp,hx]; omega
      have hbudget : b+e+5 ≤ 2*(m*(e+3)) + fuel := by
        rw [hp,hx]
        omega
      obtain ⟨A,D,ht,hr,hl,hh⟩ := ih b e hnext hbudget
      exact ⟨A,D,.step hg ht,by omega,hl,hh⟩

theorem high_band (m a d : Nat) (hm : 1 ≤ m)
    (hu : m*(d+3) < a+d+5) :
    ∃ A D : Nat, SourcePath a d A D ∧ a+d ≤ A+D ∧
      m*(D+3) < A+D+5 ∧ A+D+5 ≤ 2*(m*(D+3)) := by
  obtain ⟨A,D,hh,hr,hl,hu'⟩ := high_band_fuel m (a+d+5) a d hm hu (by omega)
  exact ⟨A,D,highPath_source hh,hr,hl,hu'⟩

#print axioms highPath_source
#print axioms high_band_fuel
#print axioms high_band
end BB6.F321SlopeBand
