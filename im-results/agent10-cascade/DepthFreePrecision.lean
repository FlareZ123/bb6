import Lean

namespace BB6.Agent10.DepthFreePrecision

/-- Ordinary propagation charges the valuation, but not the same-level
depth, since the divisibility of the small signed deficit pays for it. -/
theorem ordinary_budget (w t B v v' T b' : Nat)
    (hw : 2^w ≤ B) (hv : v ≤ v')
    (hT : T ≤ B*(v+1))
    (hb : 2^(w+t+1)*b' = 3^(t+1)*T) :
    2^(w+t+1)*(b'+v') ≤ B*(3^(t+1)*(2*v'+1)) := by
  have he : 2^(w+t+1) ≤ B*3^(t+1) := by
    rw [show w+t+1 = w+(t+1) by omega, Nat.pow_add]
    exact Nat.mul_le_mul hw (Nat.pow_le_pow_left (by decide) _)
  calc
    2^(w+t+1)*(b'+v') = 3^(t+1)*T + 2^(w+t+1)*v' := by
      rw [Nat.mul_add, hb]
    _ ≤ 3^(t+1)*(B*(v+1)) + (B*3^(t+1))*v' :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hT) (Nat.mul_le_mul_right _ he)
    _ = (B*3^(t+1))*((v+1)+v') := by
      grind
    _ ≤ (B*3^(t+1))*(2*v'+1) := Nat.mul_le_mul_left _ (by omega)
    _ = B*(3^(t+1)*(2*v'+1)) := by ac_rfl

/-- Primary resonance restarts the large exponent; the previous large
same-level depth does not appear in this inequality. -/
theorem primary_budget (Q Q' e q s b' v' : Nat)
    (he : 0 < e) (hq : Q*q ≤ e*Q') (heq : e ≤ q)
    (hb : e*b' = s*q) :
    Q*(b'+v') ≤ Q'*(s+v') := by
  apply Nat.le_of_mul_le_mul_left (c := e) _ he
  calc
    e*(Q*(b'+v')) = Q*(e*b') + (Q*e)*v' := by
      rw [Nat.mul_add, Nat.mul_add]
      congr 1 <;> ac_rfl
    _ = Q*(s*q) + (Q*e)*v' := by rw [hb]
    _ ≤ s*(e*Q') + (e*Q')*v' := by
      apply Nat.add_le_add
      · rw [show Q*(s*q) = s*(Q*q) by ac_rfl]
        exact Nat.mul_le_mul_left _ hq
      · exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _ heq) hq)
    _ = e*(Q'*(s+v')) := by
      rw [Nat.mul_add, Nat.mul_add]
      congr 1 <;> ac_rfl

/-- Exact secondary cancellation would use up the entire remaining
precision in the outgoing valuation, with no charge for same-level depth. -/
theorem secondary_budget (a w t B : Nat)
    (ha : a = w+t+1) (hw : 2^w ≤ B) :
    2^a ≤ B*3^(t+1) := by
  rw [ha, show w+t+1 = w+(t+1) by omega, Nat.pow_add]
  exact Nat.mul_le_mul hw (Nat.pow_le_pow_left (by decide) _)

/-- Cross-multiplied precision inequalities compose without rounding. -/
theorem compose (Q0 Q1 Q2 B0 B1 B2 F0 F1 : Nat)
    (hb : 0 < B1)
    (h0 : Q0*B1 ≤ Q1*(B0*F0))
    (h1 : Q1*B2 ≤ Q2*(B1*F1)) :
    Q0*B2 ≤ Q2*(B0*(F0*F1)) := by
  apply Nat.le_of_mul_le_mul_left (c := B1) _ hb
  calc
    B1*(Q0*B2) = (Q0*B1)*B2 := by ac_rfl
    _ ≤ (Q1*(B0*F0))*B2 := Nat.mul_le_mul_right _ h0
    _ = (Q1*B2)*(B0*F0) := by ac_rfl
    _ ≤ (Q2*(B1*F1))*(B0*F0) := Nat.mul_le_mul_right _ h1
    _ = B1*(Q2*(B0*(F0*F1))) := by ac_rfl

/-- A global budget at the starting entry guarantees that a current
represented child still has enough precision for the signed fatal guard. -/
theorem guard (Q0 Q B0 B F G : Nat)
    (hb : 0 < B)
    (hprop : Q0*B ≤ Q*(B0*F))
    (hglobal : (B0*F)*G < Q0) :
    B*G < Q := by
  by_cases hn : B*G < Q
  · exact hn
  have hq : Q ≤ B*G := by omega
  have h1 := Nat.mul_le_mul_right (B0*F) hq
  have h2 : Q0*B ≤ B*((B0*F)*G) := by
    calc
      Q0*B ≤ Q*(B0*F) := hprop
      _ ≤ (B*G)*(B0*F) := h1
      _ = B*((B0*F)*G) := by ac_rfl
  have h3 := Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm Q0 B] using h2) hb
  omega

#print axioms ordinary_budget
#print axioms primary_budget
#print axioms secondary_budget
#print axioms compose
#print axioms guard
end BB6.Agent10.DepthFreePrecision
