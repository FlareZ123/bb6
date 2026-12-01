import Lean

namespace BB6.Agent10.PrecisionLossPacking

/-- Subtraction of ordinary residue identities at two different levels
    having the same outgoing valuation. -/
theorem difference (v v' a s q q' Q Q' W W' d d' : Int)
    (h : a*W*Q=(s-a)*v+s*q-2*a*d)
    (h' : a*W'*Q'=(s-a)*v'+s*q'-2*a*d') :
    a*(W'*Q'-W*Q)=(s-a)*(v'-v)+s*(q'-q)-2*a*(d'-d) := by
  grind

/-- Unlike a common unweighted dyadic modulus, a*p retains the full
    factor a = 2^(t+1) and yields the sharper base-3/2 packing bound. -/
theorem small_difference
    (v v' a s q q' Q Q' W W' d d' p : Int)
    (h : a*W*Q=(s-a)*v+s*q-2*a*d)
    (h' : a*W'*Q'=(s-a)*v'+s*q'-2*a*d')
    (hp : p∣W) (hp' : p∣W')
    (hsmall : ((s-a)*(v'-v)+s*(q'-q)-2*a*(d'-d)).natAbs < (a*p).natAbs) :
    (s-a)*(v'-v)+s*(q'-q)-2*a*(d'-d)=0 := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hp'
  have hd : a*p ∣ a*(W'*Q'-W*Q) := by
    refine ⟨y*Q'-x*Q,?_⟩
    rw [hx,hy]
    grind
  rw [difference v v' a s q q' Q Q' W W' d d' h h'] at hd
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall

/-- Once the small difference vanishes, the level span bound has no
    factor growing exponentially in the valuation. Q bounds each
    signed q, D bounds the difference of the level increments. -/
theorem span_bound (dv a s dq dd Q D : Int)
    (ha : 0<a) (hr : 3*a≤2*s)
    (hQ : 0≤Q) (hD : 0≤D)
    (hq : -2*Q≤dq) (hd : dd≤D)
    (hz : (s-a)*dv+s*dq-2*a*dd=0) :
    dv≤6*Q+4*D := by
  have hc : 0<s-a := by omega
  have hs : 0≤s := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hq hs
  have h2 := Int.mul_le_mul_of_nonneg_left hd (show 0≤2*a by omega)
  have h3 : s*2≤6*(s-a) := by omega
  have h4 : 2*a≤4*(s-a) := by omega
  have h5 := Int.mul_le_mul_of_nonneg_right h3 hQ
  have h6 := Int.mul_le_mul_of_nonneg_right h4 hD
  have h7 : (s-a)*dv≤(s-a)*(6*Q+4*D) := by
    calc
      (s-a)*dv = 2*a*dd-s*dq := by omega
      _ ≤ 2*a*D+(s*2)*Q := by
        have h1' : -(s*2)*Q≤s*dq := by
          calc
            -(s*2)*Q = s*(-2*Q) := by grind
            _ ≤ s*dq := h1
        omega
      _ ≤ 4*(s-a)*D+6*(s-a)*Q := by
        have h5' : s*2*Q≤6*(s-a)*Q := h5
        have h6' : 2*a*D≤4*(s-a)*D := h6
        omega
      _ = (s-a)*(6*Q+4*D) := by grind
  exact (Int.mul_le_mul_left hc).mp h7

#print axioms difference
#print axioms small_difference
#print axioms span_bound
end BB6.Agent10.PrecisionLossPacking
