import BB429LowReturnBand

namespace BB429.LowReturnBand

/--
The exact arithmetic band for the two-section return.  These are precisely
the three inequalities needed by `zero_return` together with the high-side
bound needed by `eleven_scale_return`, written after collecting the
coefficient of `d`.  Unlike `zero_two_section_pump`, this does not impose
the coarser geometric condition `3*16^m <= 2*d*16^j`.
-/
def exactLower (m j d : Nat) : Prop :=
  72 * 16^m - 12 + 24*j ≤ d * (64 * 16^j - 1)

def exactUpper (m j d : Nat) : Prop :=
  d * (16 * 16^j - 1) ≤ 72 * 16^m - 30 + 24*j ∧
  d * (128 * 16^j - 5) ≤ 360 * 16^m + 120*j + 54 ∧
  2*d ≤ 5 * 16^m

theorem exactLower_mono {m j d d' : Nat} (hdd : d ≤ d')
    (hL : exactLower m j d) : exactLower m j d' := by
  unfold exactLower at *
  exact le_trans hL (Nat.mul_le_mul_right (64 * 16^j - 1) hdd)

theorem exactUpper_mono {m j d d' : Nat} (hdd : d ≤ d')
    (hU : exactUpper m j d') : exactUpper m j d := by
  rcases hU with ⟨h1, h2, h3⟩
  unfold exactUpper
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (Nat.mul_le_mul_right (16 * 16^j - 1) hdd) h1
  · exact le_trans (Nat.mul_le_mul_right (128 * 16^j - 5) hdd) h2
  · exact le_trans (Nat.mul_le_mul_right 2 hdd) h3

/--
Exact two-section pump.  The lower condition is monotone in `d`; the
three upper conditions are antitone.  This exposes the full return interval
rather than the narrower sufficient interval used by the original pump.
-/
theorem zero_two_section_pump_exact (m j d : Nat)
    (hm : 3 ≤ m) (hj : j < m) (hd : 6 ≤ d) (hp : d % 4 = 2)
    (hL : exactLower m j d) (hU : exactUpper m j d) :
    run (8*m + 4*j + 12) (prepared m d) =
      some (prepared m (d + 24*m + 24*j + 76)) := by
  rcases hU with ⟨hU1, hU2, hU3⟩
  have hP0 : 0 < 16^j := Nat.pow_pos (a := 16) (n := j) (by decide)
  have hcoef1 : 1 ≤ 64 * 16^j := by omega
  have hcoef2 : 1 ≤ 16 * 16^j := by omega
  have hcoef3 : 5 ≤ 128 * 16^j := by omega
  have hs1 : d * (64 * 16^j - 1) + d = 64 * (d * 16^j) := by
    have hc := Nat.sub_add_cancel hcoef1
    calc
      d * (64 * 16^j - 1) + d = d * (64 * 16^j - 1) + d * 1 := by simp
      _ = d * ((64 * 16^j - 1) + 1) := by rw [Nat.mul_add]
      _ = d * (64 * 16^j) := by rw [hc]
      _ = 64 * (d * 16^j) := by ac_rfl
  have hs2 : d * (16 * 16^j - 1) + d = 16 * (d * 16^j) := by
    have hc := Nat.sub_add_cancel hcoef2
    calc
      d * (16 * 16^j - 1) + d = d * (16 * 16^j - 1) + d * 1 := by simp
      _ = d * ((16 * 16^j - 1) + 1) := by rw [Nat.mul_add]
      _ = d * (16 * 16^j) := by rw [hc]
      _ = 16 * (d * 16^j) := by ac_rfl
  have hs3 : d * (128 * 16^j - 5) + 5*d = 128 * (d * 16^j) := by
    have hc := Nat.sub_add_cancel hcoef3
    calc
      d * (128 * 16^j - 5) + 5*d =
          d * (128 * 16^j - 5) + d * 5 := by omega
      _ = d * ((128 * 16^j - 5) + 5) := by rw [Nat.mul_add]
      _ = d * (128 * 16^j) := by rw [hc]
      _ = 128 * (d * 16^j) := by ac_rfl
  have h1 : 16 * (d * 16^j) + 21 ≤ 72 * 16^m - 9 + d + 24*j := by
    rw [← hs2]
    omega
  have h2 : 72 * 16^m - 9 + d + 24*j ≤ 64 * (d * 16^j) + 3 := by
    rw [← hs1]
    omega
  have h3 : 128 * (d * 16^j) ≤
      5 * (72 * 16^m - 9 + d + 24*j) + 99 := by
    rw [← hs3]
    omega
  have hz := zero_return m j d hm hj hd hp h1 h2 h3
  have hh := eleven_scale_return m j d hm hj hd hp hU3
  rw [show 8*m + 4*j + 12 = (4*m + 4*j + 9) + (4*m + 3) by omega,
      run_add, hz]
  simp only [Option.bind_some]
  rw [hh]
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor
  · rfl
  · omega

/-- The exact band includes the root's first (m=3) scale crossing. -/
theorem m3_d22_to218 :
    run 44 (prepared 3 22) = some (prepared 3 218) := by
  have hL : exactLower 3 2 22 := by decide
  have hU : exactUpper 3 2 22 := by decide
  simpa using zero_two_section_pump_exact 3 2 22 (by decide) (by decide)
    (by decide) (by decide) hL hU

/-- Two consecutive exact-band pumps cover the (d=434) and (d=606) starts. -/
theorem m3_d434_to778 :
    run 80 (prepared 3 434) = some (prepared 3 778) := by
  have h1 : run 40 (prepared 3 434) = some (prepared 3 606) := by
    have hL : exactLower 3 1 434 := by decide
    have hU : exactUpper 3 1 434 := by decide
    simpa using zero_two_section_pump_exact 3 1 434 (by decide) (by decide)
      (by decide) (by decide) hL hU
  have h2 : run 40 (prepared 3 606) = some (prepared 3 778) := by
    have hL : exactLower 3 1 606 := by decide
    have hU : exactUpper 3 1 606 := by decide
    simpa using zero_two_section_pump_exact 3 1 606 (by decide) (by decide)
      (by decide) (by decide) hL hU
  rw [show 80 = 40 + 40 by omega, run_add, h1]
  simp only [Option.bind_some]
  exact h2

/-- A compact local bridge through the (m=3) section states. -/
theorem m3_d22_to778 :
    run 172 (prepared 3 22) = some (prepared 3 778) := by
  have h1 := m3_d22_to218
  have h2 : run 48 (prepared 3 218) = some (prepared 3 434) := by decide
  have h3 := m3_d434_to778
  rw [show 172 = 44 + 48 + 80 by omega, run_add, h1]
  simp only [Option.bind_some]
  rw [run_add, h2]
  simp only [Option.bind_some]
  exact h3

#print axioms zero_two_section_pump_exact
#print axioms m3_d22_to778

end BB429.LowReturnBand
