import Lean
import Lean.Elab.Tactic.Omega

namespace BB6.Agent2F321LongTail

/-- A signed numerator with a separated radix has only two possible
exact multiples of its near-power modulus. `T` may be negative. -/
theorem signed_separation {Y D a K X J T B : Int}
    (hY : Y=D+a) (ha : 0≤a) (hD : 0<D) (hB : 0<B)
    (hK : 0<K) (hX : 0<X) (hXD : X≤D) (hJ : 0≤J)
    (hsmall : K*B+J+T<D) (hsmall' : K*B+J-T<D)
    (hlow : -B<J-T) (hhigh : J+a*K-T<B)
    (hBD : B≤D) (hBY : B∣Y) (hcase : X≤B ∨ B∣X)
    (hdiv : D∣K*X+J-T) :
    K*X+J=T ∨ ∃ v, 0≤v ∧ v≤K ∧ K*X=Y*v ∧ J+a*v=T := by
  obtain ⟨v,hv⟩ := hdiv
  by_cases hx : X≤B
  · have hmul := Int.mul_le_mul_of_nonneg_left hx (by omega : 0≤K)
    have hpos := Int.mul_nonneg (by omega : 0≤K) (by omega : 0≤X)
    have hlt : K*X+J-T<D := by omega
    have hgt : -D<K*X+J-T := by omega
    have hv0 : v=0 := by
      by_cases hv1 : v≤-1
      · have hm := Int.mul_le_mul_of_nonneg_left hv1 (by omega : 0≤D)
        simp at hm
        omega
      · by_cases hv2 : 1≤v
        · have hm := Int.mul_le_mul_of_nonneg_left hv2 (by omega : 0≤D)
          simp at hm
          omega
        · omega
    exact Or.inl (by simp [hv0] at hv; omega)
  · have hBX := hcase.resolve_left hx
    have hvlo : 0≤v := by
      by_cases hn : v<0
      · have hm := Int.mul_le_mul_of_nonneg_left (show v≤-1 by omega) (by omega : 0≤D)
        simp at hm
        have hp := Int.mul_le_mul_of_nonneg_right (show 1≤K by omega) (by omega : 0≤X)
        simp at hp
        omega
      · omega
    have hvhi : v≤K := by
      by_cases hn : v>K
      · have hm := Int.mul_le_mul_of_nonneg_left (show K+1≤v by omega) (by omega : 0≤D)
        rw [Int.mul_add,Int.mul_one,Int.mul_comm D K] at hm
        have hp := Int.mul_le_mul_of_nonneg_left hXD (by omega : 0≤K)
        have hka := Int.mul_nonneg ha (by omega : 0≤K)
        omega
      · omega
    have hlow' : -B<J+a*v-T := by
      have hp := Int.mul_nonneg ha hvlo
      omega
    have hhigh' : J+a*v-T<B := by
      have hp := Int.mul_le_mul_of_nonneg_left hvhi ha
      omega
    have he : J+a*v-T=Y*v-K*X := by
      rw [hY,Int.add_mul]
      omega
    have hd : B∣J+a*v-T := by
      rw [he]
      obtain ⟨y,hy⟩ := hBY
      obtain ⟨x,hx⟩ := hBX
      refine Int.dvd_sub ?_ ?_
      · exact ⟨y*v,by rw [hy,Int.mul_assoc]⟩
      · exact ⟨K*x,by rw [hx]; ac_rfl⟩
    have hz : J+a*v-T=0 := by
      obtain ⟨z,hz⟩ := hd
      by_cases h : z≤-1
      · have hp := Int.mul_le_mul_of_nonneg_left h (by omega : 0≤B)
        simp at hp
        omega
      · by_cases h' : 1≤z
        · have hp := Int.mul_le_mul_of_nonneg_left h' (by omega : 0≤B)
          simp at hp
          omega
        · have hz' : z=0 := by omega
          simp [hz'] at hz
          exact hz
    exact Or.inr ⟨v,hvlo,hvhi,by omega,by omega⟩

#print axioms signed_separation
end BB6.Agent2F321LongTail
