import Std

namespace NeedleRationalCutoff

def D (m : Nat) : Int := (2:Int)^m+3

def c8 (k : Nat) : Nat := (8*k+4)/5

theorem three_pow_bound (k : Nat) : 3^k ≤ 2^(c8 k) := by
  have hsplit : k = 5*(k/5)+k%5 := (Nat.div_add_mod k 5).symm
  have hrem := Nat.mod_lt k (by decide : 0<5)
  have hc : c8 k = 8*(k/5)+c8 (k%5) := by unfold c8; omega
  have hr : 3^(k%5) ≤ 2^(c8 (k%5)) := by
    have h : k%5=0 ∨ k%5=1 ∨ k%5=2 ∨ k%5=3 ∨ k%5=4 := by omega
    rcases h with h|h|h|h|h <;> rw [h] <;> decide
  have hq : 3^(5*(k/5)) ≤ 2^(8*(k/5)) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have he : 3^k = 3^(5*(k/5))*3^(k%5) := by
    rw [←Nat.pow_add, ←hsplit]
  rw [he,hc,Nat.pow_add]
  exact Nat.mul_le_mul hq hr

theorem pow_diff_dvd (a b : Int) (k : Nat) : a-b ∣ a^k-b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := Int.dvd_mul_of_dvd_left (c:=a) ih
    have h2 := Int.dvd_mul_right (a-b) (b^k)
    have h := Int.dvd_add h1 h2
    have he : a^(k+1)-b^(k+1) = (a^k-b^k)*a+(a-b)*b^k := by
      simp only [Int.pow_succ]
      grind
    rw [he]
    exact h

theorem reduced_dvd (n m : Nat) (C : Int) (_hm : 0<m)
    (hd : D m ∣ (2:Int)^n+C) :
    D m ∣ (-3:Int)^(n/m)*(2:Int)^(n%m)+C := by
  have h := pow_diff_dvd ((2:Int)^m) (-3) (n/m)
  have h' : D m ∣ (2:Int)^(m*(n/m))-(-3:Int)^(n/m) := by
    simpa [D,Int.pow_mul] using h
  have hp := Int.dvd_mul_of_dvd_left (c:=(2:Int)^(n%m)) h'
  have hh : (2:Int)^n = (2:Int)^(m*(n/m))*(2:Int)^(n%m) := by
    rw [←Int.pow_add, Nat.div_add_mod]
  have hs := Int.dvd_sub hd hp
  rw [hh] at hs
  have eq : (-3:Int)^(n/m)*(2:Int)^(n%m)+C = (2:Int)^(m*(n/m))*(2:Int)^(n%m)+C-((2:Int)^(m*(n/m))-(-3:Int)^(n/m))*(2:Int)^(n%m) := by grind
  rw [eq]
  exact hs

theorem two_even (z : Nat) (hz : 0<z) : ((2:Int)^z)%2=0 := by
  obtain ⟨i,rfl⟩ : ∃ i : Nat, z=i+1 := ⟨z-1,by omega⟩
  rw [Int.pow_succ,Int.mul_emod]
  simp

theorem odd_neg_three_pow (j : Nat) : ((-3:Int)^j)%2=1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Int.pow_succ,Int.mul_emod,ih]; decide

theorem twice_pow (m : Nat) (hm : 0<m) : 2^(m-1)+2^(m-1)=(2:Nat)^m := by
  have heq : m-1+1=m := by omega
  have hp : 2^(m-1+1)=(2:Nat)^(m-1)*2 := Nat.pow_succ 2 _
  rw [heq] at hp
  omega

/-- Exact bit budget for two-term cancellation. Any upper bound B on the
    bit exponent of 3^(floor(n/m)+1) is admissible. -/
theorem budget_cancellation (n m H B : Nat) (C : Int)
    (hm : 0<m) (hH : 0<H) (hc : C%2=1) (hC : C.natAbs<2^H)
    (hB : 3^(n/m+1)≤2^B)
    (hsize : H+B≤m)
    (hd : D m ∣ (2:Int)^n+C) :
    n%m=0 ∧ C= -(-3:Int)^(n/m) := by
  let k:=n/m
  let t:=n%m
  have ht : t<m := Nat.mod_lt _ hm
  have hnt : n=m*k+t := (Nat.div_add_mod n m).symm
  have hsize' : H+B≤m := hsize
  have hb : 3^(k+1)≤2^B := hB
  have hBpos : 0<B := by
    by_cases hz : B=0
    · rw [hz,Nat.pow_zero,Nat.pow_succ] at hb
      have hp : 0<3^k := Nat.pow_pos (by decide)
      omega
    · omega
  have hpowk : 3^k≤2^(B-1) := by
    have hb2 : 2^(B-1+1)=(2:Nat)^(B-1)*2 := Nat.pow_succ 2 _
    rw [show B-1+1=B by omega] at hb2
    rw [Nat.pow_succ,hb2] at hb
    omega
  have hDabs : (D m).natAbs=2^m+3 := by
    simp [D, Int.natAbs_pow, Int.natAbs_add_of_nonneg, Int.pow_nonneg]
  have hD : D m ∣ (-3:Int)^k*2^t+C := reduced_dvd n m C hm hd
  by_cases hlo : t≤H
  · have hpow : (3:Nat)^k*2^t≤2^(m-1) := by
      calc
        3^k*2^t ≤ 2^(B-1)*2^t := Nat.mul_le_mul_right _ hpowk
        _ = 2^(B-1+t) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hcsmall : C.natAbs<2^(m-1) := Nat.lt_of_lt_of_le hC (Nat.pow_le_pow_right (by decide) (by omega))
    have habs := Int.natAbs_add_le ((-3:Int)^k*2^t) C
    simp only [Int.natAbs_mul, Int.natAbs_pow] at habs
    change ((-3:Int)^k*2^t+C).natAbs≤3^k*2^t+C.natAbs at habs
    have h2 := twice_pow m hm
    have hz : (-3:Int)^k*2^t+C=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hD (by rw [hDabs]; omega)
    have ht0 : t=0 := by
      by_cases h : t=0
      · exact h
      have hmod := congrArg (fun x : Int => x%2) hz
      rw [Int.add_emod,Int.mul_emod, two_even t (by omega), hc] at hmod
      simp at hmod
    rw [ht0,Int.pow_zero,Int.mul_one] at hz
    exact ⟨ht0,by change C = -(-3:Int)^k; omega⟩
  · let h:=m-t
    have hhpos : 0<h := by dsimp [h]; omega
    have he : n+h=m*(k+1) := by rw [hnt]; dsimp [h]; rw [Nat.mul_add]; omega
    have hquo : (n+h)/m=k+1 := by rw [he,Nat.mul_div_cancel_left _ hm]
    have hrem : (n+h)%m=0 := by rw [he,Nat.mul_mod_right]
    have hdshift := Int.dvd_mul_of_dvd_left (c:=(2:Int)^h) hd
    have hds : D m ∣ (2:Int)^(n+h)+C*(2:Int)^h := by
      simpa [Int.add_mul,Int.pow_add] using hdshift
    have hd2 := reduced_dvd (n+h) m (C*2^h) hm hds
    rw [hquo,hrem,Int.pow_zero,Int.mul_one] at hd2
    have hP : (3:Nat)^(k+1)≤2^(m-1) := Nat.le_trans hb (Nat.pow_le_pow_right (by decide) (by omega))
    have hCP : C.natAbs*2^h<2^(m-1) := by
      calc
        C.natAbs*2^h < 2^H*2^h := Nat.mul_lt_mul_of_pos_right hC (Nat.two_pow_pos _)
        _=2^(H+h) := (Nat.pow_add 2 _ _).symm
        _≤2^(m-1) := Nat.pow_le_pow_right (by decide) (by dsimp [h]; omega)
    have habs := Int.natAbs_add_le ((-3:Int)^(k+1)) (C*2^h)
    simp only [Int.natAbs_pow,Int.natAbs_mul] at habs
    change ((-3:Int)^(k+1)+C*2^h).natAbs≤3^(k+1)+C.natAbs*2^h at habs
    have h2 := twice_pow m hm
    have hz : (-3:Int)^(k+1)+C*2^h=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd2 (by rw [hDabs]; omega)
    have hmod := congrArg (fun x : Int => x%2) hz
    rw [Int.add_emod,odd_neg_three_pow,Int.mul_emod,two_even h hhpos] at hmod
    simp at hmod

/-- Concrete rational specialization, using 3^5 < 2^8. -/
theorem rational_cancellation (n m H : Nat) (C : Int)
    (hm : 0<m) (hH : 0<H) (hc : C%2=1) (hC : C.natAbs<2^H)
    (hsize : H+c8 (n/m+1)≤m)
    (hd : D m ∣ (2:Int)^n+C) :
    n%m=0 ∧ C= -(-3:Int)^(n/m) :=
  budget_cancellation n m H (c8 (n/m+1)) C hm hH hc hC
    (three_pow_bound _) hsize hd

/-- A source-equation version: m is one plus the source valuation,
    and 2 L b = 2^n+d is the compact reverse-node representation. -/
theorem parent_rational_cutoff (n L b q w H : Nat) (d : Int)
    (hLo : L%2=1) (hde : d%2=0)
    (hf : 2*(L:Int)*(b:Int)=(2:Int)^n+d)
    (hb : b=(2^(w+1)+3)*q+3*2^w+w+3)
    (hH : 0<H)
    (hC : (d+(L:Int)*(5-2*((w+1:Nat):Int))).natAbs<2^H) :
    w+1 < H+c8 (n/(w+1)+1) ∨
    (n%(w+1)=0 ∧ d+(L:Int)*(5-2*((w+1:Nat):Int))= -(-3:Int)^(n/(w+1))) := by
  let m:=w+1
  let C:=d+(L:Int)*(5-2*(m:Int))
  have hm : 0<m := by dsimp [m]; omega
  have hLi : (L:Int)%2=1 := by exact_mod_cast hLo
  have hc : C%2=1 := by
    dsimp [C]
    rw [Int.add_emod,hde,Int.mul_emod,hLi,Int.sub_emod,Int.mul_emod]
    simp
  have hbI : (b:Int)=((2:Int)^(w+1)+3)*(q:Int)+3*(2:Int)^w+(w:Int)+3 := by exact_mod_cast hb
  have hp : (2:Int)^(w+1)=2*(2:Int)^w := by rw [Int.pow_succ,Int.mul_comm]
  have eq : (2:Int)^n+C = D m*((L:Int)*(2*(q:Int)+3)) := by
    dsimp [C,D,m]
    try simp only [Int.natCast_add,Int.natCast_one]
    rw [hp] at *
    grind
  have hd : D m ∣ (2:Int)^n+C := ⟨_,eq⟩
  by_cases h : m<H+c8 (n/m+1)
  · exact Or.inl h
  · exact Or.inr (rational_cancellation n m H C hm hH hc hC (by omega) hd)

/-- Quadratic upper bound on ordinary candidates, with explicit rational
    constants and no rounding ambiguity. -/
theorem ordinary_square (n m H : Nat) (hm : 0<m)
    (h : m < H+c8 (n/m+1)) :
    5*m*m < (5*H+8)*m+8*n := by
  have he : 5*m < 5*H+8*(n/m)+8 := by unfold c8 at h; omega
  have hmul := Nat.mul_lt_mul_of_pos_right he hm
  have hq := Nat.mul_le_mul_left 8 (Nat.div_mul_le_self n m)
  rw [←Nat.mul_assoc] at hq
  have heq : (5*H+8*(n/m)+8)*m=(5*H+8)*m+(8*(n/m))*m := by grind
  rw [heq] at hmul
  omega

#print axioms three_pow_bound
#print axioms budget_cancellation
#print axioms rational_cancellation
#print axioms parent_rational_cutoff
#print axioms ordinary_square
end NeedleRationalCutoff
