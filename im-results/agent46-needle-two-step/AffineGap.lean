import AffineExceptionRoster
import RotationValuation

namespace BB6.Agent46.AffineThreeAdic
open NeedleRotation NeedleRotation.Asymmetric

/-- A two-term collision in a zero sparse sum forces the third term to
    have a slightly larger valuation, bounded by the colliding coefficients. -/
theorem pair_gap (A B C : Int) (v w H : Nat) (hC : C%2=1)
    (hA : A.natAbs<2^H) (hB : B.natAbs<2^H)
    (hvw : v≠w) (hz : A*2^v+B*2^v+C*2^w=0) : v<w ∧ w≤v+H := by
  have hlt : v<w := by
    by_cases h : v<w
    · exact h
    · exfalso
      apply three_odd_min C A B w v v hC (by omega) (by omega)
      omega
  refine ⟨hlt,?_⟩
  let k:=w-v
  have hk : w=v+k := by dsimp [k]; omega
  have hzero : (2:Int)^v*(A+B+C*2^k)=0 := by
    rw [hk,Int.pow_add] at hz
    grind
  have hp : (2:Int)^v≠0 := Int.pow_ne_zero (by decide)
  have he : C*2^k=-(A+B) := by have := (Int.mul_eq_zero.mp hzero).resolve_left hp; omega
  have habs := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg] at habs
  change C.natAbs*2^k=(A+B).natAbs at habs
  have hsum := Int.natAbs_add_le A B
  have hpos : 1≤C.natAbs := Int.natAbs_pos.mpr (by omega)
  have hle := Nat.mul_le_mul_right (2^k) hpos
  rw [Nat.one_mul] at hle
  have hb : 2^k<2^(H+1) := by rw [Nat.pow_succ]; omega
  have hkH : k≤H := by
    by_cases h : k≤H
    · exact h
    · have := Nat.pow_le_pow_right (by decide : 0<2) (show H+1≤k by omega)
      omega
  omega

/-- Odd coefficients in a vanishing three-term sparse sum: if the last two
    valuations differ, the first collides with one and their gap is small. -/
theorem three_gap (A B C : Int) (u v w H : Nat)
    (hA : A%2=1) (hB : B%2=1) (hC : C%2=1)
    (hAb : A.natAbs<2^H) (hBb : B.natAbs<2^H) (hCb : C.natAbs<2^H)
    (hvw : v≠w) (hz : A*2^u+B*2^v+C*2^w=0) :
    (u=v ∨ u=w) ∧ v≤w+H ∧ w≤v+H := by
  by_cases h : u=v
  · subst u
    have hh := pair_gap A B C v w H hC hAb hBb hvw hz
    exact ⟨Or.inl rfl,by omega,hh.2⟩
  · have he : u=w := by
      by_cases hh : u=w
      · exact hh
      · exact False.elim (three_odd_distinct A B C u v w hA hB hC h hh hvw hz)
    subst u
    have hz' : A*2^w+C*2^w+B*2^v=0 := by omega
    have hh := pair_gap A C B w v H hB hAb hCb (by omega) hz'
    exact ⟨Or.inr rfl,hh.2,by omega⟩

/-- If a collision implies m|ka+x, and a lies within B of a multiple of m,
    a large enough modulus forces the small integer relation exactly. -/
theorem near_multiple (m a x k P B : Nat)
    (hm : 0<m) (hsmall : k*B+x<m)
    (hnear : ((a:Int)-(m:Int)*(P:Int)).natAbs≤B) (hd : m∣k*a+x) : k∣x := by
  obtain ⟨q,hq⟩ := hd
  have hqi : (k:Int)*(a:Int)+(x:Int)=(m:Int)*(q:Int) := by exact_mod_cast hq
  let y : Int := (k:Int)*((a:Int)-(m:Int)*(P:Int))+(x:Int)
  have hy : (m:Int)∣y := by
    refine ⟨(q:Int)-(k:Int)*(P:Int),?_⟩
    dsimp [y]
    grind
  have habs := Int.natAbs_add_le ((k:Int)*((a:Int)-(m:Int)*(P:Int))) (x:Int)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at habs
  have hle := Nat.mul_le_mul_left k hnear
  have hb : y.natAbs<(m:Int).natAbs := by simpa [y] using (show ((k:Int)*((a:Int)-(m:Int)*(P:Int))+(x:Int)).natAbs<m by omega)
  have hy0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hy hb
  have hxd : (k:Int)∣(x:Int) := by
    refine ⟨(m:Int)*(P:Int)-(a:Int),?_⟩
    dsimp [y] at hy0
    grind
  exact_mod_cast hxd

/-- Uniform coefficient-bit budget when floor(a/m) is bounded by J. -/
def gapBudget (r H₂ H₃ J : Nat) : Nat := H₂+H₃+(4*r+4)*(J+1)+4

private theorem pow3_coarse (j : Nat) : 3^j≤2^(2*j) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide : 3≤2^2) _

/-- After a good rotation, any denominator not dividing a must force
    divisibility of the cumulative binary valuation x by 2r or 2r+1,
    provided its modulus is larger than the coefficient gap budget. -/
theorem gap_resonance
    (r a m x H₂ H₃ J : Nat) (N C : Int)
    (hm : 0<m) (hx : 0<x) (hodd : C%2=1)
    (hJ : a/m≤J)
    (hmid : (C-(2:Int)^x*N).natAbs<2^H₂)
    (hconst : (3*C).natAbs<2^H₃)
    (hwidth : width m ((2*r+1)*a) (x+1)+width m a H₂+width m 0 H₃<m)
    (hsize : (2*r+1)*gapBudget r H₂ H₃ J+x<m)
    (hdiv : denominator m∣value [((2:Int)^x,(2*r+1)*a),(C-(2:Int)^x*N,a),(3*C,0)]) :
    m∣a ∨ (2*r)∣x ∨ (2*r+1)∣x := by
  let E:=(2*r+1)*a
  let B:=gapBudget r H₂ H₃ J
  obtain ⟨h,hh,hr₁,hr₂,hr₃⟩ := exists_weighted_shift m E a _ _ _ hwidth
  have hc : ((2:Int)^x).natAbs<2^(x+1) := by
    rw [Int.natAbs_pow,Nat.pow_succ]
    change 2^x<2^x*2
    have hp:=Nat.two_pow_pos x
    omega
  have h₁ := rotated_term_small m h E (x+1) ((2:Int)^x) hh hc hr₁
  have h₂ := rotated_term_small m h a H₂ _ hh hmid hr₂
  have h₃ := rotated_term_small m h 0 H₃ _ hh hconst (by simpa [Nat.mod_eq_of_lt hh] using hr₃)
  have hm2 : 2≤m := by simp [width] at hwidth; omega
  have hz := rotation_zero_of_three_small m h E a _ _ _ hm2 h₁ h₂ h₃ hdiv
  let P:=(a+h)/m
  let Q:=(E+h)/m
  let u:=(E+h)%m+x
  let v:=(a+h)%m
  let A: Int:=(-3)^Q
  let D: Int:=(C-(2:Int)^x*N)*(-3)^P
  have he : A*2^u+D*2^v+3*C*2^h=0 := by
    simp only [rotate,List.map_cons,List.map_nil,rotateTerm,value,Int.add_zero] at hz
    simp [Nat.div_eq_of_lt hh,Nat.mod_eq_of_lt hh] at hz
    dsimp [A,D,u,v,P,Q]
    rw [Int.pow_add]
    grind
  have hpow : (2:Int)^x%2=0 := by
    rw [show x=x-1+1 by omega,Int.pow_succ,Int.mul_emod]; simp
  have hAo : A%2=1 := odd_neg_three_pow Q
  have hD0 : (C-(2:Int)^x*N)%2=1 := by rw [Int.sub_emod,Int.mul_emod,hpow,hodd]; simp
  have hDo : D%2=1 := odd_mul_neg_three_pow _ _ hD0
  have hCo : (3*C)%2=1 := by rw [Int.mul_emod,hodd]; decide
  have hAdiv : a<(J+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
  have hP : P≤J+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [show (J+1+1)*m=(J+1)*m+m by rw [Nat.add_mul,Nat.one_mul]]
    omega
  have hQ : Q≤(2*r+1)*(J+1) := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    have hle := Nat.mul_lt_mul_of_pos_left hAdiv (show 0<2*r+1 by omega)
    rw [←Nat.mul_assoc] at hle
    rw [show ((2*r+1)*(J+1)+1)*m=(2*r+1)*(J+1)*m+m by rw [Nat.add_mul,Nat.one_mul]]
    dsimp [E] at *
    omega
  have hAQ : 2*Q<B := by
    have hh := Nat.mul_le_mul_left 2 hQ
    have hB : 2*((2*r+1)*(J+1)) < B := by dsimp [B,gapBudget]; grind
    omega
  have hAb : A.natAbs<2^B := by
    simp only [A,Int.natAbs_pow]
    change 3^Q<2^B
    exact Nat.lt_of_le_of_lt (pow3_coarse Q) (Nat.pow_lt_pow_right (by decide) hAQ)
  have hDB : H₂+2*P≤B := by
    have hh:=Nat.mul_le_mul_left 2 hP
    have hB : H₂+2*(J+1)≤B := by dsimp [B,gapBudget]; grind
    omega
  have hDb : D.natAbs<2^B := by
    simp only [D,Int.natAbs_mul,Int.natAbs_pow]
    change (C-(2:Int)^x*N).natAbs*3^P<2^B
    calc
      _ < 2^H₂*3^P := Nat.mul_lt_mul_of_pos_right hmid (Nat.pow_pos (by decide))
      _ ≤ 2^H₂*2^(2*P) := Nat.mul_le_mul_left _ (pow3_coarse P)
      _ = 2^(H₂+2*P) := (Nat.pow_add _ _ _).symm
      _ ≤ 2^B := Nat.pow_le_pow_right (by decide) hDB
  have hCb : (3*C).natAbs<2^B := Nat.lt_of_lt_of_le hconst (Nat.pow_le_pow_right (by decide) (by dsimp [B,gapBudget]; omega))
  by_cases hvh : v=h
  · left
    refine ⟨P,?_⟩
    have hspec:=Nat.div_add_mod (a+h) m
    change m*P+v=a+h at hspec
    omega
  right
  obtain ⟨hcol,hv,hg⟩ := three_gap A D (3*C) u v h B hAo hDo hCo hAb hDb hCb hvh he
  have hspec:=Nat.div_add_mod (a+h) m
  change m*P+v=a+h at hspec
  have hnear : ((a:Int)-(m:Int)*(P:Int)).natAbs≤B := by
    have hspec' : (m:Int)*(P:Int)+(v:Int)=(a:Int)+(h:Int) := by exact_mod_cast hspec
    omega
  have hspecE:=Nat.div_add_mod (E+h) m
  have heqE : m*Q+u=E+h+x := by dsimp [Q,u]; omega
  rcases hcol with hcol|hcol
  · left
    have hE : a≤E := by dsimp [E]; rw [Nat.add_mul,Nat.one_mul]; omega
    have hPQ : P≤Q := Nat.div_le_div_right (by omega)
    have hdiv' : m∣2*r*a+x := by
      refine ⟨Q-P,?_⟩
      rw [Nat.mul_sub_left_distrib]
      dsimp [E] at heqE
      rw [Nat.add_mul,Nat.one_mul] at heqE
      omega
    have hsmall : 2*r*B+x<m := by
      have hh := Nat.mul_le_mul_right B (show 2*r≤2*r+1 by omega)
      change (2*r+1)*B+x<m at hsize
      omega
    exact near_multiple m a x (2*r) P B hm hsmall hnear hdiv'
  · right
    have hdiv' : m∣(2*r+1)*a+x := by
      refine ⟨Q,?_⟩
      dsimp [E] at heqE
      omega
    exact near_multiple m a x (2*r+1) P B hm hsize hnear hdiv'

#print axioms pair_gap
#print axioms three_gap
#print axioms near_multiple
#print axioms gap_resonance
end BB6.Agent46.AffineThreeAdic
