import DepthFreeStep
import DepthFreeEven
import SignedDyadicFatal

namespace BB6.Agent10.DepthFreePrecision

private theorem pow2_not_three (n : Nat) : ¬(3:Int)∣(2:Int)^n := by
  have h : (2^n:Nat)%3=1 ∨ (2^n:Nat)%3=2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  intro hd
  have hd' : 3∣(2^n:Nat) := by exact_mod_cast hd
  have hm := Nat.mod_eq_zero_of_dvd hd'
  omega

private theorem pow_div {a n : Nat} (h : a≤n) : (2:Int)^a∣(2:Int)^n := by
  rw [show n=a+(n-a) by omega,Int.pow_add]
  exact Int.dvd_mul_right _ _

/-- A guarded representation excludes the exact direct fatal gate. -/
theorem rep_no_direct {k x : Nat} (R : Rep k x)
    (hg : R.B*(seam k+1)<R.A) :
    x+(2*k+3)≠2^(k+3) := by
  intro he
  have hC : (3:Int)∣(R.C:Int) := by exact_mod_cast R.hC3
  have hsmall : (R.b+(↑(2*k+3:Nat):Int)).natAbs<((2:Int)^R.a).natAbs := by
    rw [Int.natAbs_pow]
    change (R.b+(↑(2*k+3:Nat):Int)).natAbs < 2^R.a
    have hle := Int.natAbs_add_le R.b (↑(2*k+3:Nat):Int)
    rw [Int.natAbs_natCast] at hle
    have h1 : R.b.natAbs+(2*k+3)≤R.B := by simp [Rep.B,seam]
    have h2 : R.B≤R.B*(seam k+1) := by
      simpa using Nat.mul_le_mul_left R.B (show 1≤seam k+1 by omega)
    have h3 := Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) hg
    exact Nat.lt_of_le_of_lt hle h3
  have h := BB6.Agent10.SignedDyadic.no_direct
    ((2:Int)^R.a) (R.C:Int) R.b (↑(2*k+3:Nat):Int) ((2:Int)^(k+3))
    hC (pow2_not_three _) (pow_div R.ha) hsmall
  apply h
  have hc : (x:Int)+(↑(2*k+3:Nat):Int)=(2:Int)^(k+3) := by exact_mod_cast he
  rw [←R.hx]
  omega

/-- A guarded representation excludes every final adjacent even fatal
exit, regardless of its closing depth. -/
theorem rep_no_even_fatal {k x n : Nat} (R : Rep k x)
    (hg : R.B*(seam k+1)<R.A) :
    x+2^n*seam k≠2^(k+4)+seam k := by
  intro he
  have hC : (3:Int)∣(R.C:Int) := by exact_mod_cast R.hC3
  have hcomp : (2:Int)^R.a∣(2:Int)^n ∨ (2:Int)^n∣(2:Int)^R.a := by
    rcases Nat.le_total R.a n with h|h
    · exact Or.inl (pow_div h)
    · exact Or.inr (pow_div h)
  have hpos : 1≤(2:Int)^n := by
    have hp : 1≤(2^n:Nat) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast hp
  have hs : (R.b.natAbs+(↑(seam k):Int).natAbs)*((↑(seam k):Int).natAbs+1)
      < ((2:Int)^R.a).natAbs := by simpa [Int.natAbs_pow,Rep.B,Rep.A] using hg
  have h := BB6.Agent10.SignedDyadic.no_even
    ((2:Int)^R.a) (R.C:Int) R.b (seam k:Int) ((2:Int)^(k+4)) ((2:Int)^n)
    hC R.hb3 (pow2_not_three _) (pow_div (by have := R.ha; omega)) hcomp hpos hs
  apply h
  rw [←R.hx]
  exact_mod_cast he

theorem chain_direct_budget {k0 x0 k x F : Nat}
    (P : Chain k0 x0 k x F) (R0 : Rep k0 x0)
    (fatal : x+(2*k+3)=2^(k+3)) :
    R0.A≤(R0.B*F)*(seam k+1) := by
  by_cases hb : R0.A≤(R0.B*F)*(seam k+1)
  · exact hb
  · exfalso
    have hg : (R0.B*F)*(seam k+1)<R0.A := by omega
    obtain ⟨R,hp⟩ := chain_represent P R0 hg
    exact rep_no_direct R (guard R0.A R.A R0.B R.B F (seam k+1) R.B_pos hp hg) fatal

theorem chain_even_fatal_budget {k0 x0 k x F n : Nat}
    (P : Chain k0 x0 k x F) (R0 : Rep k0 x0)
    (fatal : x+2^n*seam k=2^(k+4)+seam k) :
    R0.A≤(R0.B*F)*(seam k+1) := by
  by_cases hb : R0.A≤(R0.B*F)*(seam k+1)
  · exact hb
  · exfalso
    have hg : (R0.B*F)*(seam k+1)<R0.A := by omega
    obtain ⟨R,hp⟩ := chain_represent P R0 hg
    exact rep_no_even_fatal R (guard R0.A R.A R0.B R.B F (seam k+1) R.B_pos hp hg) fatal

/-- An ordinary successful even return either consumes the valuation-only
budget already, or pays the remaining precision in its closing depth. -/
theorem chain_even_return_budget {k0 x0 k x F n q : Nat}
    (P : Chain k0 x0 k x F) (R0 : Rep k0 x0)
    (hq : seam k<q) (hq2 : q≤2*seam k)
    (ret : x+2^n*q=2^(k+4)+seam k) :
    R0.A≤(R0.B*F)*(2*seam k+1) ∨ R0.A≤2^n*(R0.B*F) := by
  by_cases hb : R0.A≤(R0.B*F)*(2*seam k+1)
  · exact Or.inl hb
  · right
    have hg : (R0.B*F)*(2*seam k+1)<R0.A := by omega
    have hg' : (R0.B*F)*(seam k+1)<R0.A :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hg
    obtain ⟨R,hp⟩ := chain_represent P R0 hg'
    have hs := guard R0.A R.A R0.B R.B F (2*seam k+1) R.B_pos hp hg
    let M := 2^(k+4-R.a)
    have hM : M%2=0 := by
      dsimp [M]
      have hh : 0<k+4-R.a := by have := R.ha; omega
      rw [show k+4-R.a=k+4-R.a-1+1 by omega,Nat.pow_succ]
      omega
    have hAM : (2:Int)^R.a*(M:Int)=(2:Int)^(k+4) := by
      dsimp [M]
      rw [←Int.pow_add,show R.a+(k+4-R.a)=k+4 by have := R.ha; omega]
    have heq : (2:Int)^R.a*(R.C:Int)+R.b+(2:Int)^n*(q:Int)
        =(2:Int)^R.a*(M:Int)+(seam k:Int) := by
      rw [←R.hx,hAM]
      exact_mod_cast ret
    have ⟨hres,hA⟩ := signed_even_return R.a n R.C M (seam k) q R.b
      R.hodd hM hq hq2 hs heq
    have hB : R.B=2*seam k := by simp [Rep.B,hres]; omega
    rw [hB] at hp
    have hA' : R.A≤2^n*(2*seam k) :=
      Nat.le_trans hA (Nat.mul_le_mul_left _ hq2)
    exact closing_depth_budget R0.A R.A R0.B F (seam k) n
      (by simp [seam]) hp hA'

#print axioms rep_no_direct
#print axioms rep_no_even_fatal
#print axioms chain_direct_budget
#print axioms chain_even_fatal_budget
#print axioms chain_even_return_budget

end BB6.Agent10.DepthFreePrecision
