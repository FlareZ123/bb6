import Lean

namespace BB429Q0Macro.RankBarrier

/-- The middle coefficient may vary with scale. Every choice in [21,25]
    maintains overlap with 13 and 41, even with the extra successor guard. -/
def adaptiveCoeffs (A : Nat → Nat) (k : Nat) : List Nat := [4,7,13,A k,41]
def upperPlus (a k : Nat) : Nat := (a*16^k-22-6*k)/24
def lowerPlus (a k : Nat) : Nat := (a*16^k+12*k+21)/48

theorem interval_plus_guards (a k u : Nat)
    (hroom : 22+6*k≤a*16^k) (hl : lowerPlus a k≤u) (hh : u≤upperPlus a k) :
    24*u+22+6*k≤a*16^k ∧ a*16^k+11+12*k≤48*u+37 := by
  unfold lowerPlus upperPlus at *
  omega

private theorem scale_room_plus (k : Nat) (hk : 5≤k) : 256*(k+1)≤16^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 5≤k
    · have h' := ih h
      rw [Nat.pow_succ]
      omega
    · have h' : k=4 := by omega
      subst k
      decide

private theorem base_cover_plus (A : Nat → Nat) (hA : 21≤A 5 ∧ A 5≤25) (u : Nat)
    (hu : 1000000≤u) (hh : u≤upperPlus 41 5) :
    ∃ a, a∈adaptiveCoeffs A 5 ∧ 22+6*5≤a*16^5 ∧ lowerPlus a 5≤u ∧ u≤upperPlus a 5 := by
  by_cases h : u≤upperPlus (A 5) 5
  · refine ⟨A 5,by simp [adaptiveCoeffs],?_,?_,h⟩
    · omega
    · unfold lowerPlus; omega
  · exact ⟨41,by simp [adaptiveCoeffs],by decide,by unfold lowerPlus; omega,hh⟩

private theorem next_cover_plus (A : Nat → Nat) (k u : Nat) (hk : 5≤k)
    (hA : 21≤A (k+1) ∧ A (k+1)≤25)
    (hl : upperPlus 41 k<u) (hh : u≤upperPlus 41 (k+1)) :
    ∃ a, a∈adaptiveCoeffs A (k+1) ∧ 22+6*(k+1)≤a*16^(k+1) ∧
      lowerPlus a (k+1)≤u ∧ u≤upperPlus a (k+1) := by
  have hs := scale_room_plus k hk
  have hlow := Nat.mul_le_mul_right (16^(k+1)) hA.1
  have hhigh := Nat.mul_le_mul_right (16^(k+1)) hA.2
  by_cases h4 : u≤upperPlus 4 (k+1)
  · refine ⟨4,by simp [adaptiveCoeffs],?_,?_,h4⟩
    · rw [Nat.pow_succ]; omega
    · unfold upperPlus at hl; unfold lowerPlus; rw [Nat.pow_succ]; omega
  by_cases h7 : u≤upperPlus 7 (k+1)
  · refine ⟨7,by simp [adaptiveCoeffs],?_,?_,h7⟩
    · rw [Nat.pow_succ]; omega
    · unfold upperPlus at h4; unfold lowerPlus; rw [Nat.pow_succ] at *; omega
  by_cases h13 : u≤upperPlus 13 (k+1)
  · refine ⟨13,by simp [adaptiveCoeffs],?_,?_,h13⟩
    · rw [Nat.pow_succ]; omega
    · unfold upperPlus at h7; unfold lowerPlus; rw [Nat.pow_succ] at *; omega
  by_cases hmid : u≤upperPlus (A (k+1)) (k+1)
  · refine ⟨A (k+1),by simp [adaptiveCoeffs],?_,?_,hmid⟩
    · have hs' : 4096*(k+1)≤16^(k+1) := by rw [Nat.pow_succ]; omega
      omega
    · unfold upperPlus at h13; unfold lowerPlus
      have hs' : 4096*(k+1)≤16^(k+1) := by rw [Nat.pow_succ]; omega
      omega
  · refine ⟨41,by simp [adaptiveCoeffs],?_,?_,hh⟩
    · rw [Nat.pow_succ]; omega
    · unfold upperPlus at hmid; unfold lowerPlus
      have hs' : 4096*(k+1)≤16^(k+1) := by rw [Nat.pow_succ]; omega
      omega

/-- Gap-free arithmetic coverage under the strengthened guard, with a
    scale-dependent middle coefficient. -/
theorem adaptive_chain_cover (A : Nat → Nat) (hA : ∀ j, 21≤A j ∧ A j≤25)
    (k u : Nat) (hk : 5≤k) (hu : 1000000≤u) (hh : u≤upperPlus 41 k) :
    ∃ a j, a∈adaptiveCoeffs A j ∧ 5≤j ∧ j≤k ∧
      24*u+22+6*j≤a*16^j ∧ a*16^j+11+12*j≤48*u+37 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 5≤k
    · by_cases hprev : u≤upperPlus 41 k
      · obtain ⟨a,j,ha,hj,hj',h1,h2⟩ := ih h hprev
        exact ⟨a,j,ha,hj,by omega,h1,h2⟩
      · obtain ⟨a,ha,hroom,hlo,hhi⟩ := next_cover_plus A k u h (hA _) (by omega) hh
        obtain ⟨h1,h2⟩ := interval_plus_guards a (k+1) u hroom hlo hhi
        exact ⟨a,k+1,ha,by omega,by omega,h1,h2⟩
    · have he : k+1=5 := by omega
      rw [he] at hh
      obtain ⟨a,ha,hroom,hlo,hhi⟩ := base_cover_plus A (hA 5) u hu hh
      obtain ⟨h1,h2⟩ := interval_plus_guards a 5 u hroom hlo hhi
      exact ⟨a,5,ha,by omega,by omega,h1,h2⟩

theorem adaptive_chain_cover_all (A : Nat → Nat) (hA : ∀ j, 21≤A j ∧ A j≤25)
    (u : Nat) (hu : 1000000≤u) :
    ∃ a j, a∈adaptiveCoeffs A j ∧ 5≤j ∧
      24*u+22+6*j≤a*16^j ∧ a*16^j+11+12*j≤48*u+37 := by
  let k := u+5
  have hk : 5≤k := by dsimp [k]; omega
  have hs := scale_room_plus k hk
  have hh : u≤upperPlus 41 k := by unfold upperPlus; dsimp [k] at hs ⊢; omega
  obtain ⟨a,j,ha,hj,_,h1,h2⟩ := adaptive_chain_cover A hA k u hk hu hh
  exact ⟨a,j,ha,hj,h1,h2⟩

#print axioms adaptive_chain_cover
#print axioms adaptive_chain_cover_all
end BB429Q0Macro.RankBarrier
