import Lean

/-! Exact rank-offset rigidity between two long contracting runs.
The arithmetic core is independent of the four-digit q0 source adapter. -/
namespace BoundaryRunRigidity
set_option maxHeartbeats 2000000

/-- If the large scale is divisible by the combined connector/run modulus,
then the small signed residual cannot be a nonzero multiple of it. -/
theorem residual_zero {m n A W S K x q z B C σ : Int}
    (hm : 0 < m) (hn : 0 < n) (hA : m*n ∣ A)
    (hx : 0 < x ∧ x ≤ S) (hq : -W ≤ q ∧ q ≤ W)
    (hB : 0 ≤ B ∧ B ≤ m) (hC : 0 ≤ C ∧ C ≤ K*B)
    (hK : 0 ≤ K) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : W+S+K < n)
    (he : m*n*z = B*A + σ*x+B*q+C) :
    σ*x+B*q+C=0 ∧ m*n*z=B*A := by
  have hW : 0 ≤ W := by omega
  have hS : 0 ≤ S := by omega
  have hmx : S ≤ m*S := by
    have hh := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ m by omega) hS
    simpa using hh
  have hmq : B*q ≤ m*W := by
    calc
      B*q ≤ B*W := Int.mul_le_mul_of_nonneg_left hq.2 hB.1
      _ ≤ m*W := Int.mul_le_mul_of_nonneg_right hB.2 hW
  have hmq' : -(m*W) ≤ B*q := by
    calc
      -(m*W) ≤ -(B*W) := by
        have hh := Int.mul_le_mul_of_nonneg_right hB.2 hW
        omega
      _ = B*(-W) := by simp [Int.mul_neg]
      _ ≤ B*q := Int.mul_le_mul_of_nonneg_left hq.1 hB.1
  have hmC : C ≤ m*K := by
    calc
      C ≤ K*B := hC.2
      _ ≤ K*m := Int.mul_le_mul_of_nonneg_left hB.2 hK
      _ = m*K := by ac_rfl
  have hσx : -S ≤ σ*x ∧ σ*x ≤ S := by
    rcases hσ with rfl|rfl <;> simp <;> omega
  have hstrict : m*(W+S+K) < m*n := Int.mul_lt_mul_of_pos_left hsmall hm
  rw [Int.mul_add,Int.mul_add] at hstrict
  have hlo : -(m*n) < σ*x+B*q+C := by omega
  have hhi : σ*x+B*q+C < m*n := by omega
  obtain ⟨a,ha⟩ := hA
  have hdiv : σ*x+B*q+C = m*n*(z-B*a) := by
    rw [ha] at he
    rw [Int.mul_sub]
    have ht : B*(m*n*a)=m*n*(B*a) := by ac_rfl
    omega
  have hmn : 0 < m*n := Int.mul_pos hm hn
  have hzero : z-B*a=0 := by
    by_cases hp : 0 < z-B*a
    · have hh := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤z-B*a by omega) (show 0≤m*n by omega)
      rw [Int.mul_one] at hh
      omega
    · by_cases hneg : z-B*a<0
      · have hh := Int.mul_le_mul_of_nonneg_left (show z-B*a≤-1 by omega) (show 0≤m*n by omega)
        rw [Int.mul_neg,Int.mul_one] at hh
        omega
      · omega
  rw [hzero,Int.mul_zero] at hdiv
  exact ⟨hdiv,by omega⟩

/-- In the nondegenerate case, the rank offset is bounded independently of
run length. The same residual also determines the next small coordinate. -/
theorem offset_bound {S K x q B C σ : Int}
    (hx : 0 < x ∧ x ≤ S) (hB : 0 < B)
    (hC : 0 ≤ C ∧ C ≤ K*B) (hK : 0≤K)
    (hσ : σ=1 ∨ σ=-1) (he : σ*x+B*q+C=0) :
    -(S+K) ≤ q ∧ q ≤ S+K := by
  have hS : 0≤S := by omega
  have hBS : S≤B*S := by
    have hh := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤B by omega) hS
    simpa using hh
  have hσx : -S ≤ σ*x ∧ σ*x ≤ S := by
    rcases hσ with rfl|rfl <;> simp <;> omega
  constructor
  · apply Classical.byContradiction; intro hn
    have hh := Int.mul_lt_mul_of_pos_left (show q < -(S+K) by omega) hB
    rw [Int.mul_neg,Int.mul_add] at hh
    have hcomm : B*K=K*B := Int.mul_comm ..
    omega
  · apply Classical.byContradiction; intro hn
    have hh := Int.mul_lt_mul_of_pos_left (show S+K < q by omega) hB
    rw [Int.mul_add] at hh
    have hnon : 0≤B*K := Int.mul_nonneg (by omega) hK
    omega

/-- Pair transfer: if a connector has scale `m` and the following pure run
has scale `n`, the residual vanishes, the connector coefficient is positive,
and the seam is confined to a short rank-offset interval. -/
theorem pair_rigidity {m n A W S K x q z B C σ : Int}
    (hm : 0<m) (hn : 0<n) (hA : m*n ∣ A)
    (hx : 0<x ∧ x≤S) (hz : 0<z)
    (hq : -W≤q ∧ q≤W) (hB : 0≤B ∧ B≤m)
    (hC : 0≤C ∧ C≤K*B) (hK : 0≤K)
    (hσ : σ=1 ∨ σ=-1) (hsmall : W+S+K<n)
    (he : m*n*z = B*A + σ*x+B*q+C) :
    0<B ∧ σ*x+B*q+C=0 ∧ m*n*z=B*A ∧ -(S+K)≤q ∧ q≤S+K := by
  obtain ⟨hr,hh⟩ := residual_zero hm hn hA hx hq hB hC hK hσ hsmall he
  have hp : 0<B := by
    apply Classical.byContradiction; intro hneg
    have hb0 : B=0 := by omega
    rw [hb0,Int.zero_mul] at hh
    have hpos := Int.mul_pos (Int.mul_pos hm hn) hz
    omega
  exact ⟨hp,hr,hh,offset_bound hx hp hC hK hσ hr⟩

/-- Two seam offsets in the same short interval cannot be separated by a
full long run of strictly increasing rank. -/
theorem triple_no_go {S K R q1 q2 : Int}
    (h1 : -(S+K)≤q1 ∧ q1≤S+K)
    (h2 : -(S+K)≤q2 ∧ q2≤S+K)
    (hsep : 3*R≤q2-q1) (hlong : 2*(S+K)<3*R) : False := by omega

#print axioms residual_zero
#print axioms offset_bound
#print axioms pair_rigidity
#print axioms triple_no_go
end BoundaryRunRigidity
