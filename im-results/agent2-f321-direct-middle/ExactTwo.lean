import Lean
namespace BB6.Agent2F321AlternatingBudget
def ExactTwo (n x : Nat) : Prop := ∃ v, v%2=1 ∧ x=2^n*v

theorem exactTwo_exists (x : Nat) (hx : 0<x) : ∃ n, ExactTwo n x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2=1
    · exact ⟨0,x,h,by simp⟩
    · have hpos : 0<x/2 := by omega
      obtain ⟨n,v,hv,he⟩ := ih (x/2) (by omega) hpos
      refine ⟨n+1,v,hv,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2 v,←Nat.mul_assoc,←he]
      omega

theorem exactTwo_mod {n x : Nat} (hx : ExactTwo n x) :
    x%2^(n+1)=2^n := by
  obtain ⟨v,hv,rfl⟩ := hx
  rw [Nat.pow_succ, Nat.mul_mod_mul_left]
  simp [hv]

theorem exactTwo_unique {p s x : Nat} (hp : ExactTwo p x) (hs : ExactTwo s x) : p=s := by
  apply Classical.byContradiction
  intro hn
  have contra (a b : Nat) (ha : ExactTwo a x) (hb : ExactTwo b x) (hlt : a<b) : False := by
    obtain ⟨v,_,he⟩ := hb
    have hd : 2^(a+1)∣x := by
      rw [he]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [exactTwo_mod ha] at hz
    have hpos := Nat.two_pow_pos a
    omega
  by_cases hh : p<s
  · exact contra p s hp hs hh
  · exact contra s p hs hp (by omega)

theorem exactTwo_cancel_odd {p s b X Y w : Nat} (hw : w%2=1)
    (hp : ExactTwo p X) (hs : ExactTwo s Y)
    (hsmall : s<b) (hd : 2^b∣w*X+Y) : p=s := by
  apply Classical.byContradiction
  intro hn
  have hx : ExactTwo p (w*X) := by
    obtain ⟨v,hv,he⟩ := hp
    refine ⟨w*v,by rw [Nat.mul_mod,hw,hv],?_⟩
    rw [he]; ac_rfl
  have contra (a z w : Nat) (ha : ExactTwo a z) (hb : 2^(a+1)∣w)
      (hd : 2^(a+1)∣z+w) : False := by
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod,exactTwo_mod ha,Nat.mod_eq_zero_of_dvd hb,Nat.add_zero,
      Nat.mod_eq_of_lt] at hm
    · have hpos := Nat.two_pow_pos a
      omega
    · rw [Nat.pow_succ]
      have hpos := Nat.two_pow_pos a
      omega
  by_cases hlt : p<s
  · refine contra p (w*X) Y hx ?_ ?_
    · obtain ⟨v,_,he⟩ := hs
      rw [he]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show p+1≤s by omega)) _
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show p+1≤b by omega)) hd
  · refine contra s Y (w*X) hs ?_ ?_
    · obtain ⟨v,_,he⟩ := hx
      rw [he]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show s+1≤p by omega)) _
    · have hh := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show s+1≤b by omega)) hd
      simpa only [Nat.add_comm (w*X) Y] using hh

theorem exactTwo_four {n u x : Nat} (hu : u%2=1) (he : x=4^n*u) :
    ExactTwo (2*n) x := by
  refine ⟨u,hu,?_⟩
  rw [he,Nat.pow_mul]

theorem exactTwo_twice_four {n u x : Nat} (hu : u%2=1) (he : x=2*4^n*u) :
    ExactTwo (2*n+1) x := by
  refine ⟨u,hu,?_⟩
  rw [he,Nat.pow_succ,Nat.pow_mul]
  change 2*4^n*u=4^n*2*u
  ac_rfl

#print axioms exactTwo_exists
#print axioms exactTwo_unique
#print axioms exactTwo_cancel_odd
#print axioms exactTwo_four
#print axioms exactTwo_twice_four
end BB6.Agent2F321AlternatingBudget
