import OddRepeat

namespace Agent22.G16
open Agent27.G16

/-- Same-residue adjacent states either remain separated by five with no
upper-output carry, or merge at the first upper-output carry. -/
theorem adjacent_gap_certificate (x : Nat) (w : List Signal)
    (hx : 2 ≤ x) :
    ((runOrd (x+5) w).1 = (runOrd x w).1+5 ∧ CarryFree (runOrd (x+5) w).2) ∨
    ((runOrd (x+5) w).1 = (runOrd x w).1 ∧ ¬ CarryFree (runOrd (x+5) w).2) := by
  induction w generalizing x with
  | nil =>
    left
    simp [runOrd, CarryFree]
  | cons e w ih =>
    cases e with
    | quiet =>
      simpa [runOrd, ordinary, free_cons, isCarry] using ih x hx
    | add a =>
      have h : x+5+a = (x+a)+5 := by omega
      simpa [runOrd, ordinary, free_cons, isCarry, h] using ih (x+a) (by omega)
    | carry c =>
      by_cases he : (x+c-2)%2=0
      · have hu : (x+5+c-2)%2 ≠ 0 := by omega
        let z := (x+c-2)/2+2
        have hz : 2 ≤ z := by dsimp [z]; omega
        have hs : (x+5+c-2+9)/2 = z+5 := by dsimp [z]; omega
        simpa [runOrd, ordinary, he, hu, hs, free_cons, isCarry, z] using ih z hz
      · have hu : (x+5+c-2)%2 = 0 := by omega
        let z := (x+c-2+9)/2
        have hs : (x+5+c-2)/2+2 = z := by dsimp [z]; omega
        right
        constructor
        · simp [runOrd, ordinary, he, hu, hs, z]
        · simp [runOrd, ordinary, he, hu, free_cons, isCarry]

theorem adjacent_sync_suffix_certificate (x : Nat) (u v : List Signal)
    (hx : 2 ≤ x) (h : ¬ CarryFree (runOrd (x+5) u).2) :
    runOrd (runOrd (x+5) u).1 v = runOrd (runOrd x u).1 v := by
  rcases adjacent_gap_certificate x u hx with h' | h'
  · exact False.elim (h h'.2)
  · rw [h'.1]

def carryCount : List Signal → Nat
  | [] => 0
  | e::w => (if isCarry e then 1 else 0) + carryCount w

def gapExcess (x y : Nat) : Nat := (y-x)/5-1

theorem carry_gap_excess (x y c : Nat) (hx : 2 ≤ x)
    (hxy : x ≤ y) (hr : x%5=y%5) :
    2 * gapExcess (ordinary x (.carry c)).1 (ordinary y (.carry c)).1 ≤
      gapExcess x y := by
  have hy : 2 ≤ y := by omega
  have ho := ordinary_same_residue_order x y (.carry c) hx hxy hr
  have h1 := carry_twice x c hx
  have h2 := carry_twice y c hy
  unfold gapExcess
  omega

theorem gap_contraction_certificate (x y : Nat) (w : List Signal)
    (hx : 2 ≤ x) (hxy : x ≤ y) (hr : x%5=y%5) :
    2^(carryCount w) * gapExcess (runOrd x w).1 (runOrd y w).1 ≤
      gapExcess x y := by
  induction w generalizing x y with
  | nil => simp [carryCount, runOrd]
  | cons e w ih =>
    have ho := ordinary_same_residue_order x y e hx hxy hr
    have hi := ih (ordinary x e).1 (ordinary y e).1
      (ordinary_ge_two x e hx) ho.1 ho.2
    cases e with
    | quiet => simpa [runOrd, ordinary, carryCount, isCarry] using hi
    | add a =>
      have h : gapExcess (x+a) (y+a) = gapExcess x y := by
        unfold gapExcess
        omega
      simpa [runOrd, ordinary, carryCount, isCarry, h] using hi
    | carry c =>
      have h := carry_gap_excess x y c hx hxy hr
      have hh := Nat.mul_le_mul_left 2 hi
      have hh' := Nat.le_trans hh h
      change 2^(1+carryCount w) * gapExcess (runOrd (ordinary x (.carry c)).1 w).1
        (runOrd (ordinary y (.carry c)).1 w).1 ≤ gapExcess x y
      rw [Nat.add_comm 1 (carryCount w), Nat.pow_succ, Nat.mul_comm (2^(carryCount w)) 2, Nat.mul_assoc]
      exact hh'

/-- For a starting interval of width at most 5*2^A within one residue
class, the image interval contains at most two states, differing by five. -/
theorem bounded_residue_gap_certificate (x y : Nat) (w : List Signal)
    (hx : 2 ≤ x) (hxy : x ≤ y) (hr : x%5=y%5)
    (hwidth : (y-x)/5 ≤ 2^(carryCount w)) :
    (runOrd y w).1 ≤ (runOrd x w).1+5 := by
  have hb := gap_contraction_certificate x y w hx hxy hr
  have ho := runOrd_same_residue_order x y w hx hxy hr
  have hp : 0 < (2:Nat)^(carryCount w) := Nat.pow_pos (by decide)
  by_cases hn : (runOrd y w).1 ≤ (runOrd x w).1+5
  · exact hn
  · have he : 1 ≤ gapExcess (runOrd x w).1 (runOrd y w).1 := by
      unfold gapExcess
      omega
    have hm := Nat.mul_le_mul_left ((2:Nat)^(carryCount w)) he
    rw [Nat.mul_one] at hm
    have hs : gapExcess x y < (2:Nat)^(carryCount w) := by
      unfold gapExcess
      omega
    omega

theorem bounded_residue_image_certificate (lo hi x : Nat) (w : List Signal)
    (hlo : 2 ≤ lo) (hlx : lo ≤ x) (hxh : x ≤ hi)
    (hr : lo%5=hi%5) (hxr : lo%5=x%5)
    (hwidth : (hi-lo)/5 ≤ 2^(carryCount w)) :
    (runOrd x w).1 = (runOrd lo w).1 ∨
    (runOrd x w).1 = (runOrd lo w).1+5 := by
  have hh := bounded_residue_gap_certificate lo hi w hlo (by omega) hr hwidth
  have h1 := runOrd_same_residue_order lo x w hlo hlx hxr
  have h2 := runOrd_same_residue_order x hi w (by omega) hxh (hxr.symm.trans hr)
  omega

end Agent22.G16

#print axioms Agent22.G16.adjacent_gap_certificate
#print axioms Agent22.G16.adjacent_sync_suffix_certificate
#print axioms Agent22.G16.gap_contraction_certificate
#print axioms Agent22.G16.bounded_residue_gap_certificate
#print axioms Agent22.G16.bounded_residue_image_certificate
