import BB429CorrectedQuadratic

namespace BB429.DoubleResonance

/-- Cleared-denominator corrected polynomial. X,Y,Z share denominator K;
    its value divided by R*K^3 is 18x²-2z²x/R-z*y. -/
def correctedPoly (R K X Y Z : Int) : Int :=
  18*R*K*X*X-2*Z*Z*X-R*K*Z*Y

private theorem poly_x_mono (R K X X' Y Z : Int)
    (hR : 64≤R) (hK : 0≤K) (hX : K≤X) (hXX : X≤X')
    (hZ : 0≤Z) (hZ' : Z≤17*K) :
    correctedPoly R K X Y Z ≤ correctedPoly R K X' Y Z := by
  have hK2 : 0≤K*K := Int.mul_nonneg hK hK
  have hzz := Int.mul_le_mul hZ' hZ' hZ (by omega : 0≤17*K)
  have h1 := Int.mul_le_mul_of_nonneg_right hR (show 0≤K*K by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left (show 2*K≤X+X' by omega) (show 0≤R*K by exact Int.mul_nonneg (by omega) hK)
  have hfactor : 0≤18*R*K*(X+X')-2*Z*Z := by grind +ring
  have hp := Int.mul_nonneg (show 0≤X'-X by omega) hfactor
  unfold correctedPoly
  grind +ring

private theorem poly_y_antitone (R K X Y Y' Z : Int)
    (hR : 0≤R) (hK : 0≤K) (hZ : 0≤Z) (hYY : Y≤Y') :
    correctedPoly R K X Y' Z ≤ correctedPoly R K X Y Z := by
  have h := Int.mul_le_mul_of_nonneg_left hYY (Int.mul_nonneg (Int.mul_nonneg hR hK) hZ)
  unfold correctedPoly
  omega

private theorem poly_z_antitone (R K X Y Z Z' : Int)
    (hR : 0≤R) (hK : 0≤K) (hX : 0≤X) (hY : 0≤Y)
    (hZ : 0≤Z) (hZZ : Z≤Z') :
    correctedPoly R K X Y Z' ≤ correctedPoly R K X Y Z := by
  have h1 := Int.mul_le_mul hZZ hZZ hZ (show 0≤Z' by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right h1 hX
  have h3 := Int.mul_le_mul_of_nonneg_right hZZ (Int.mul_nonneg (Int.mul_nonneg hR hK) hY)
  unfold correctedPoly
  grind +ring

/-- Exact extrema over a corrected-polynomial rectangle. Using a common
    denominator allows the proof to avoid any floating point arithmetic. -/
theorem corrected_rectangle (R K X Y Z XL XU YL YU ZL ZU : Int)
    (hR : 64≤R) (hK : 0≤K) (hXL : K≤XL) (hYL : 0≤YL)
    (hZL : 0≤ZL) (hZU : ZU≤17*K)
    (hx : XL≤X) (hx' : X≤XU) (hy : YL≤Y) (hy' : Y≤YU)
    (hz : ZL≤Z) (hz' : Z≤ZU) :
    correctedPoly R K XL YU ZU ≤ correctedPoly R K X Y Z ∧
      correctedPoly R K X Y Z ≤ correctedPoly R K XU YL ZL := by
  constructor
  · calc
      _ ≤ correctedPoly R K X YU ZU := poly_x_mono _ _ _ _ _ _ hR hK hXL hx (by omega) hZU
      _ ≤ correctedPoly R K X Y ZU := poly_y_antitone _ _ _ _ _ _ (by omega) hK (by omega) hy'
      _ ≤ _ := poly_z_antitone _ _ _ _ _ _ (by omega) hK (by omega) (by omega) (by omega) hz'
  · calc
      _ ≤ correctedPoly R K XU Y Z := poly_x_mono _ _ _ _ _ _ hR hK (by omega) hx' (by omega) (by omega)
      _ ≤ correctedPoly R K XU YL Z := poly_y_antitone _ _ _ _ _ _ (by omega) hK (by omega) hy
      _ ≤ _ := poly_z_antitone _ _ _ _ _ _ (by omega) hK (by omega) hYL hZL hz

#print axioms corrected_rectangle
end BB429.DoubleResonance
