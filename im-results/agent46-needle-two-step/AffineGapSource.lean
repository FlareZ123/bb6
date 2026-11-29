import AffineGap

namespace BB6.Agent46.AffineThreeAdic
open NeedleRotation NeedleRotation.Asymmetric

/-- The original unmultiplied polynomial AP, with n=2r. -/
def apPoly (A : Int) : Nat → Int
  | 0 => 0
  | n+1 => A^(n+1)-3*apPoly A n

theorem apPoly_factor (A : Int) (n : Nat) :
    (A+3)*apPoly A n=A^(n+1)-A*(-3)^n := by
  induction n with
  | zero => simp [apPoly,Int.pow_one]
  | succ n ih =>
    simp only [apPoly,Int.pow_succ (-3)]
    rw [show A^(n+1+1)=A^(n+1)*A by rw [Int.pow_succ]]
    grind

private theorem pow_difference_dvd (D A B : Int) (n : Nat) (h : D∣A-B) : D∣A^n-B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : A^(n+1)-B^(n+1)=A*(A^n-B^n)+(A-B)*B^n := by simp only [Int.pow_succ]; grind
    rw [he]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right ih) (Int.dvd_mul_of_dvd_left h)

theorem apPoly_congr (D A B : Int) (n : Nat) (h : D∣A-B) : D∣apPoly A n-apPoly B n := by
  induction n with
  | zero => simp [apPoly,Int.pow_one]
  | succ n ih =>
    have he : apPoly A (n+1)-apPoly B (n+1)=A^(n+1)-B^(n+1)-3*(apPoly A n-apPoly B n) := by simp only [apPoly]; grind
    rw [he]
    exact Int.dvd_sub (pow_difference_dvd D A B _ h) (Int.dvd_mul_of_dvd_right ih)

private theorem pow_odd (B : Int) (n : Nat) (h : B%2=1) : B^n%2=1 := by
  induction n with
  | zero => simp [apPoly]
  | succ n ih => rw [Int.pow_succ,Int.mul_emod,ih,h]; decide

theorem apPoly_parity (B : Int) (n : Nat) (h : B%2=1) : apPoly B n%2=(n:Int)%2 := by
  induction n with
  | zero => simp [apPoly]
  | succ n ih =>
    simp only [apPoly,Int.natCast_succ]
    rw [Int.sub_emod,Int.mul_emod,pow_odd B _ h,ih]
    omega

/-- A coarse coefficient bound requiring no materialization of A=2^a. -/
theorem apPoly_bound (B : Int) (n T : Nat) (hB : B.natAbs≤T) :
    (apPoly B n).natAbs≤(T+3)^n := by
  induction n with
  | zero => simp [apPoly,Int.pow_one]
  | succ n ih =>
    have h1 := Int.natAbs_sub_le (B^(n+1)) (3*apPoly B n)
    rw [Int.natAbs_pow,Int.natAbs_mul] at h1
    change (apPoly B (n+1)).natAbs≤B.natAbs^(n+1)+3*(apPoly B n).natAbs at h1
    have h2 : B.natAbs^(n+1)≤T*(T+3)^n := by
      rw [Nat.pow_succ,Nat.mul_comm _ B.natAbs]
      exact Nat.mul_le_mul hB (Nat.pow_le_pow_left (by omega) _)
    have h3 := Nat.mul_le_mul_left 3 ih
    rw [Nat.pow_succ,Nat.mul_add]
    have he : (T+3)^n*T=T*(T+3)^n := Nat.mul_comm _ _
    rw [he]
    omega

private theorem three_pow_bound (j : Nat) : 3^j≤2^(2*j) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide : 3≤2^2) _

/-- The extra (A+3) factor in the three-term equation obscures this case:
    when m|a, the original AP polynomial reduces to an even integer with
    bounded size. The odd correction then makes divisibility impossible. -/
theorem divisor_a_impossible
    (r a m P x H₃ J : Nat) (C : Int)
    (hm : 0<m) (ha : 0<a) (hJ : a/m≤J) (hodd : C%2=1)
    (hC : (3*C).natAbs<2^H₃)
    (hfit : x+4*r*(J+1)+2≤m) (hfitC : H₃+2≤m)
    (hP : ((2:Int)^a+3)*(P:Int)+(3:Int)^(2*r)=((2:Int)^a)^(2*r))
    (hdiv : denominator m∣(2:Int)^x*2^a*(P:Int)+C) : ¬ m∣a := by
  intro hd
  let A : Int := 2^a
  let j:=a/m
  let B : Int := (-3)^j
  let D := denominator m
  have hj : a=m*j := by dsimp [j]; exact (Nat.mul_div_cancel' hd).symm
  have hB : D∣A-B := by
    have hbase : D∣(2:Int)^m-(-3:Int) := by simp [D,denominator]
    have hh := pow_difference_dvd D ((2:Int)^m) (-3) j hbase
    dsimp [A,B]
    rw [hj,Int.pow_mul]
    exact hh
  have hN : (-3:Int)^(2*r)=(3:Int)^(2*r) := by rw [Int.pow_mul,Int.pow_mul]; rfl
  have hF := apPoly_factor A (2*r)
  have hp : (A+3)*(A*(P:Int))=A^(2*r+1)-A*(-3)^(2*r) := by
    rw [Int.pow_succ,hN]
    change (A+3)*(P:Int)+(3:Int)^(2*r)=A^(2*r) at hP
    grind
  have hA : A+3≠0 := by dsimp [A]; have : 0≤(2:Int)^a := Int.pow_nonneg (by decide); omega
  have hAP : A*(P:Int)=apPoly A (2*r) := by
    have he : (A+3)*(A*(P:Int)-apPoly A (2*r))=0 := by grind
    exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp he).resolve_left hA)
  let F := (2:Int)^x*apPoly B (2*r)+C
  have hdiv' : D∣(2:Int)^x*apPoly A (2*r)+C := by
    change D∣(2:Int)^x*A*(P:Int)+C at hdiv
    rw [Int.mul_assoc,hAP] at hdiv
    exact hdiv
  have hdiff : D∣(2:Int)^x*(apPoly A (2*r)-apPoly B (2*r)) := Int.dvd_mul_of_dvd_right (apPoly_congr D A B (2*r) hB)
  have hdivF : D∣F := by
    have he : F=((2:Int)^x*apPoly A (2*r)+C)-(2:Int)^x*(apPoly A (2*r)-apPoly B (2*r)) := by dsimp [F]; grind
    rw [he]
    exact Int.dvd_sub hdiv' hdiff
  have hFo : F%2=1 := by
    have hpar := apPoly_parity B (2*r) (odd_neg_three_pow j)
    have hpar0 : apPoly B (2*r)%2=0 := by omega
    dsimp [F]
    rw [Int.add_emod,Int.mul_emod,hpar0,hodd]
    simp
  have hT : B.natAbs≤2^(2*J) := by
    simp only [B,Int.natAbs_pow]
    change 3^j≤2^(2*J)
    exact Nat.le_trans (three_pow_bound j) (Nat.pow_le_pow_right (by decide) (by omega))
  have hpoly := apPoly_bound B (2*r) (2^(2*J)) hT
  have hT2 : 2^(2*J)+3≤2^(2*J+2) := by
    rw [Nat.pow_add]
    have hp:=Nat.two_pow_pos (2*J)
    omega
  have hpoly2 : (apPoly B (2*r)).natAbs≤2^(4*r*(J+1)) := by
    calc
      _ ≤ (2^(2*J)+3)^(2*r) := hpoly
      _ ≤ (2^(2*J+2))^(2*r) := Nat.pow_le_pow_left hT2 _
      _ = 2^(4*r*(J+1)) := by rw [←Nat.pow_mul]; congr 1; grind
  have hterm : ((2:Int)^x*apPoly B (2*r)).natAbs≤2^(m-2) := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    change 2^x*(apPoly B (2*r)).natAbs≤2^(m-2)
    calc
      _ ≤ 2^x*2^(4*r*(J+1)) := Nat.mul_le_mul_left _ hpoly2
      _ = 2^(x+4*r*(J+1)) := (Nat.pow_add _ _ _).symm
      _ ≤ 2^(m-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hC' : C.natAbs<2^(m-2) := by
    rw [Int.natAbs_mul] at hC
    change 3*C.natAbs<2^H₃ at hC
    exact Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) (by omega) : 2^H₃≤2^(m-2))
  have hsum := Int.natAbs_add_le ((2:Int)^x*apPoly B (2*r)) C
  have hDm : D.natAbs=2^m+3 := by simp [D,denominator,Int.natAbs_pow,Int.natAbs_add_of_nonneg,Int.pow_nonneg]
  have hm2 : 2≤m := by omega
  have hpow : 2^m=4*2^(m-2) := by change 2^m=2^2*2^(m-2); rw [←Nat.pow_add,show 2+(m-2)=m by omega]
  have hFsmall : F.natAbs<D.natAbs := by dsimp [F]; rw [hDm,hpow]; omega
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdivF hFsmall
  omega

#print axioms apPoly_factor
#print axioms apPoly_congr
#print axioms apPoly_parity
#print axioms apPoly_bound
#print axioms divisor_a_impossible
end BB6.Agent46.AffineThreeAdic
