import Agent1SignedCoordinateNormalForm

/-!
# Centered-Y residual interface for the #623 root cocycle

This file isolates the one-dimensional residual update needed by the
buffered ternary middle-block argument. It is an algebraic consequence of
the signed-coordinate hypotheses in Agent1SignedCoordinateNormalForm.

It does not yet prove that every authentic root transition supplies those
hypotheses; the source-to-signed-coordinate bridge remains a separate
obligation.
-/

namespace BB6.Agent27CenteredYResidualUpdate

/-- Sector-dependent centering constants for Y = 2h - c_s. -/
def centeredConstant : Sector → Int
  | .LO => 18
  | .LE => 10
  | .RO => 2
  | .RE => 4

/-- Target sector determined by source sector and output orientation. -/
def nextSector : Sector → Branch → Sector
  | .LO, .L => .LO
  | .LO, .R => .RO
  | .LE, .L => .LE
  | .LE, .R => .RE
  | .RO, .L => .LE
  | .RO, .R => .RE
  | .RE, .L => .LO
  | .RE, .R => .RO

/-- Centered residual z = Y - c_s = 2h - c_s. -/
def centeredY (s : Sector) (h : Int) : Int :=
  2*h - centeredConstant s

/-- Width of the centered-Y low-boundary buffer from the middle-block certificate. -/
def centeredYBufferWidth (ell : Int) : Int := 4*(9*ell+22)

/-- Correction in the positive-sign (left-output) update. -/
def kappaPlus (s : Sector) (D R : Int) : Int :=
  corrC s .L D R + corrF s .L D R +
    centeredConstant s - centeredConstant (nextSector s .L)

/-- Correction in the negative-sign (right-output) update. -/
def kappaMinus (s : Sector) (D R : Int) : Int :=
  corrC s .R D R + corrF s .R D R -
    centeredConstant s - centeredConstant (nextSector s .R)

/-- Left-output signed coordinates give z' = z - 6q' + kappa. -/
theorem centeredY_left_update (s : Sector) (h q hp qp C F : Int)
    (hx : 2*hp = 2*h - 18*q + C)
    (hy : 6*qp = 18*q + F) :
    centeredY (nextSector s .L) hp =
      centeredY s h - 6*qp +
        (C + F + centeredConstant s - centeredConstant (nextSector s .L)) := by
  simp [centeredY]
  omega

/-- Right-output signed coordinates give z' = -z - 6q' + kappa. -/
theorem centeredY_right_update (s : Sector) (h q hp qp C F : Int)
    (hx : 2*hp = -8*h - 18*q + C)
    (hy : 6*qp = 6*h + 18*q + F) :
    centeredY (nextSector s .R) hp =
      - centeredY s h - 6*qp +
        (C + F - centeredConstant s - centeredConstant (nextSector s .R)) := by
  simp [centeredY]
  omega

/-- Left-output update specialized to the exact correction tables. -/
theorem centeredY_left_update_from_corrections
    (s : Sector) (h q hp qp D R : Int)
    (hx : 2*hp = 2*h - 18*q + corrC s .L D R)
    (hy : 6*qp = 18*q + corrF s .L D R) :
    centeredY (nextSector s .L) hp =
      centeredY s h - 6*qp + kappaPlus s D R := by
  simpa [kappaPlus] using
    centeredY_left_update s h q hp qp (corrC s .L D R) (corrF s .L D R) hx hy

/-- Right-output update specialized to the exact correction tables. -/
theorem centeredY_right_update_from_corrections
    (s : Sector) (h q hp qp D R : Int)
    (hx : 2*hp = -8*h - 18*q + corrC s .R D R)
    (hy : 6*qp = 6*h + 18*q + corrF s .R D R) :
    centeredY (nextSector s .R) hp =
      - centeredY s h - 6*qp + kappaMinus s D R := by
  simpa [kappaMinus] using
    centeredY_right_update s h q hp qp (corrC s .R D R) (corrF s .R D R) hx hy

/--
The left-output correction is bounded by the source depth package
D ∈ [-ell, ell+1], R ∈ [0,ell]. The constant 44 includes the sector
change; this is the buffer bound used by the middle-block argument.
-/
theorem centeredY_left_correction_bound (s : Sector) (ell D R : Int)
    (hDlo : -ell ≤ D) (hDhi : D ≤ ell+1)
    (hRlo : 0 ≤ R) (hRhi : R ≤ ell) :
    -(10*ell+44) ≤ kappaPlus s D R ∧
      kappaPlus s D R ≤ 10*ell+44 := by
  cases s <;> simp [kappaPlus, corrC, corrF, centeredConstant, nextSector] <;> omega

/--
The right-output correction has the slightly sharper bound
|kappa| ≤ 10*ell+34 under the same source depth inequalities.
-/
theorem centeredY_right_correction_bound (s : Sector) (ell D R : Int)
    (hDlo : -ell ≤ D) (hDhi : D ≤ ell+1)
    (hRlo : 0 ≤ R) (hRhi : R ≤ ell) :
    -(10*ell+34) ≤ kappaMinus s D R ∧
      kappaMinus s D R ≤ 10*ell+34 := by
  cases s <;> simp [kappaMinus, corrC, corrF, centeredConstant, nextSector] <;> omega

/-- The left-output correction is strictly below the chosen ternary scale. -/
theorem centeredY_left_correction_inside_buffer (s : Sector) (ell D R P : Int)
    (hDlo : -ell ≤ D) (hDhi : D ≤ ell+1)
    (hRlo : 0 ≤ R) (hRhi : R ≤ ell)
    (hP : centeredYBufferWidth ell < P) :
    -P < kappaPlus s D R ∧ kappaPlus s D R < P := by
  have hb := centeredY_left_correction_bound s ell D R hDlo hDhi hRlo hRhi
  dsimp [centeredYBufferWidth] at hP
  constructor <;> omega

/-- The right-output correction is strictly below the chosen ternary scale. -/
theorem centeredY_right_correction_inside_buffer (s : Sector) (ell D R P : Int)
    (hDlo : -ell ≤ D) (hDhi : D ≤ ell+1)
    (hRlo : 0 ≤ R) (hRhi : R ≤ ell)
    (hP : centeredYBufferWidth ell < P) :
    -P < kappaMinus s D R ∧ kappaMinus s D R < P := by
  have hb := centeredY_right_correction_bound s ell D R hDlo hDhi hRlo hRhi
  dsimp [centeredYBufferWidth] at hP
  constructor <;> omega


/--
The left-output correction feeds directly into the existing one-extra-digit
carry lemma. Once the centered-Y correction is inside (-P,P), the quotient
carry in r + kappa = 3*P*carry + rem is in {-1,0,1}.
-/
theorem centeredY_left_one_extra_digit_carry
    (s : Sector) (ell D R P r carry rem : Int)
    (hDlo : -ell ≤ D) (hDhi : D ≤ ell+1)
    (hRlo : 0 ≤ R) (hRhi : R ≤ ell)
    (hPbuf : centeredYBufferWidth ell < P)
    (hr0 : 0 ≤ r) (hr1 : r < 3*P)
    (hdiv : r + kappaPlus s D R = 3*P*carry + rem)
    (hrem0 : 0 ≤ rem) (hrem1 : rem < 3*P) :
    -1 ≤ carry ∧ carry ≤ 1 := by
  have hκ := centeredY_left_correction_inside_buffer
    s ell D R P hDlo hDhi hRlo hRhi hPbuf
  have hP : 0 < P := by
    dsimp [centeredYBufferWidth] at hPbuf
    omega
  exact one_extra_digit_carry_bound P r (kappaPlus s D R) carry rem
    hP hr0 hr1 hκ.1 hκ.2 hdiv hrem0 hrem1

/--
Right-output counterpart of the one-extra-digit carry bound.
-/
theorem centeredY_right_one_extra_digit_carry
    (s : Sector) (ell D R P r carry rem : Int)
    (hDlo : -ell ≤ D) (hDhi : D ≤ ell+1)
    (hRlo : 0 ≤ R) (hRhi : R ≤ ell)
    (hPbuf : centeredYBufferWidth ell < P)
    (hr0 : 0 ≤ r) (hr1 : r < 3*P)
    (hdiv : r + kappaMinus s D R = 3*P*carry + rem)
    (hrem0 : 0 ≤ rem) (hrem1 : rem < 3*P) :
    -1 ≤ carry ∧ carry ≤ 1 := by
  have hκ := centeredY_right_correction_inside_buffer
    s ell D R P hDlo hDhi hRlo hRhi hPbuf
  have hP : 0 < P := by
    dsimp [centeredYBufferWidth] at hPbuf
    omega
  exact one_extra_digit_carry_bound P r (kappaMinus s D R) carry rem
    hP hr0 hr1 hκ.1 hκ.2 hdiv hrem0 hrem1

#print axioms centeredY_left_update
#print axioms centeredY_right_update
#print axioms centeredY_left_update_from_corrections
#print axioms centeredY_right_update_from_corrections
#print axioms centeredY_left_correction_bound
#print axioms centeredY_right_correction_bound
#print axioms centeredY_left_correction_inside_buffer
#print axioms centeredY_right_correction_inside_buffer
#print axioms centeredY_left_one_extra_digit_carry
#print axioms centeredY_right_one_extra_digit_carry

end BB6.Agent27CenteredYResidualUpdate
