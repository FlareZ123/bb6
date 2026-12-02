import ChargeGrowth

namespace Agent27.G16.ChargeFluxBound
open G16MassWords G16MassBridge
open Agent27.G16.AppendCharge Agent27.G16.ChargeGrowth

theorem minThree_lift (d : Nat) (w : List Nat) (hw : MinThree w) :
    MinThree (liftN d w) := by
  induction d generalizing w with
  | zero => exact hw
  | succ d ih =>
    exact ih (massNext w) (minThree_next w hw)

theorem charge_mass_flux (w : List Nat) (hw : MinThree w) :
    w.sum ≤ oneCharge w + (massNext w).sum := by
  have hh := (run_minThree 0 0 w hw).2.1
  unfold oneCharge massNext
  omega

theorem partial_charge_mass (d : Nat) (w : List Nat) (hw : MinThree w) :
    w.sum ≤ AppendCharge.weighted (charges d w)+(liftN d w).sum := by
  induction d generalizing w with
  | zero => simp [charges,AppendCharge.weighted,liftN]
  | succ d ih =>
    have h := ih (massNext w) (minThree_next w hw)
    have hf := charge_mass_flux w hw
    simp only [charges,AppendCharge.weighted,liftN]
    omega

theorem total_charge_mass (w : List Nat) (hw : MinThree w) :
    w.sum ≤ totalCharge w := by
  have h := partial_charge_mass w.sum w hw
  rw [relaxed_empty w.sum w hw (Nat.le_refl _)] at h
  simpa [totalCharge] using h

/-- Decompose exact charge without assuming any prefix is safe. -/
theorem total_charge_split (d : Nat) (w : List Nat) (hw : MinThree w) :
    totalCharge w=AppendCharge.weighted (charges d w)+2^d*totalCharge (liftN d w) := by
  let v := liftN d w
  have hv : MinThree v := minThree_lift d w hw
  have he : liftN v.sum v=[] := relaxed_empty v.sum v hv (Nat.le_refl _)
  have he' : liftN (d+v.sum) w=[] := by
    rw [liftN_add]
    exact he
  rw [totalCharge_at_empty w (d+v.sum) hw he',weighted_split]
  rfl

/-- A partial tower is already a useful lower-bound certificate:
the uncomputed tail contributes at least its exact remaining mass. -/
theorem partial_charge_lower (d : Nat) (w : List Nat) (hw : MinThree w) :
    AppendCharge.weighted (charges d w)+2^d*(liftN d w).sum≤totalCharge w := by
  rw [total_charge_split d w hw]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (total_charge_mass _ (minThree_lift d w hw))) _

/-- Lower bound grows monotonically with each additional computed layer. -/
theorem lower_step (d : Nat) (w : List Nat) (hw : MinThree w) :
    AppendCharge.weighted (charges d w)+2^d*(liftN d w).sum ≤
      AppendCharge.weighted (charges (d+1) w)+2^(d+1)*(liftN (d+1) w).sum := by
  rw [weighted_split d 1 w,liftN_add,Nat.pow_succ]
  simp only [charges,AppendCharge.weighted,liftN,Nat.mul_zero,Nat.add_zero]
  have h := charge_mass_flux _ (minThree_lift d w hw)
  have h' := Nat.mul_le_mul_left ((2:Nat)^d) h
  rw [Nat.mul_add] at h'
  rw [Nat.mul_assoc]
  omega

#print axioms total_charge_mass
#print axioms total_charge_split
#print axioms partial_charge_lower
#print axioms lower_step
end Agent27.G16.ChargeFluxBound
