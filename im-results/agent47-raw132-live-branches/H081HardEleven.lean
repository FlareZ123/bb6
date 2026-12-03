import H081ResidualCombined

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Bottom 3 mod 4: the separator survives the paired resets and the
preserved unary block is exposed, with an explicit three-run carrier. -/
theorem pair_bottom_three_prefix (h u : Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,4*u+7])
      (sect (List.replicate (h+1) 1) 1 [u+2,3*(u+2)+2,3]) := by
  let W := List.replicate (h+1) 1
  let U := List.replicate (2*u+3) 1 ++ 0::W
  have h1 := sect_gap1_even h 0 [] [4*u+7]
  rw [← List.replicate_succ'] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [2*h+2,4*u+7] 1 1)) (zeq_refl _) h1
  have h2 := sect_gap1_odd_end (2*u+3) 0 (0::W)
  rw [show 2*(2*u+3)+1=4*u+7 by omega,ones_prefix_one] at h2
  have h3 := sect_reset_blank 1 0 (1::U)
  have h3' := live_adjust (zeq_symm (sect_blank_gap _ 3)) (zeq_refl _) h3
  have h4 := sect_gap1_odd_inner 0 2 1 U []
  have h5 := sect_reset_blank 2 2 U
  have h6 := sect_reset_pairs 1 (u+1) 2 (0::W) [3]
  have h6' : LiveAt (pairCost 1 (u+1)) (sect U 3 [2,3])
      (sect ((u+2)::0::W) 3 [2+3*(u+1),3]) := by
    have he : U=1::(List.replicate (2*(u+1)) 1 ++ 0::W) := by
      unfold U
      rw [show 2*u+3=2*(u+1)+1 by omega,List.replicate_succ,List.cons_append]
    rw [he]
    simpa only [show 1+(u+1)=u+2 by omega] using h6
  have h7 := sect_reset_pos (u+2) 0 (2+3*(u+1)) W [3]
  have h7' : LiveAt (8+(u+2)) (sect ((u+2)::0::W) 3 [2+3*(u+1),3])
      (sect W 1 [u+2,3*(u+2)+2,3]) := by
    simpa only [Nat.add_zero,show 2+3*(u+1)+3=3*(u+2)+2 by omega] using h7
  have hj := live_join (live_join (live_join (live_join (live_join (live_join h1' h2) h3') h4) h5) h6') h7'
  refine ⟨_,?_,hj⟩
  omega

/-- The complete bottom 11 mod 16 branch has a positive return to
the original balanced pair cone. No bound on either input is used. -/
theorem balanced_bottom_eleven_return (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=11) :
    Affine.PairReturn n m := by
  let h := n/2-1
  let q := m/16
  have hn' : n=2*h+2 := by unfold BalancedPair at hb; omega
  have hm' : m=16*q+11 := by omega
  obtain ⟨t,ht,hl⟩ := pair_bottom_three_prefix h (4*q+1)
  rw [show 4*(4*q+1)+7=m by omega,← hn',
    show 4*q+1+2=4*q+3 by omega,
    show 3*(4*q+3)+2=(12*q+10)+1 by omega,List.replicate_succ] at hl
  have h2 := sect_odd_burst_three q (12*q+10) (List.replicate h 1) [3]
  rw [show 12*q+10+q+2=13*q+12 by omega] at h2
  simp only [boostRuns,show 3+3*(q+1)=3*(q+2) by omega] at h2
  let a := 13*q+12
  let v := h/2
  unfold Affine.PairReturn
  by_cases he : h%2=0
  · have hh : h=2*v := by omega
    rw [hh] at hl h2
    have h3 := finish_even a v [3*(q+2)] (by unfold a; omega)
    have hbal : BalancedPair (a+v) (3*(q+2)+3*(v+1)) := by
      unfold BalancedPair at *
      omega
    exact ⟨_,_,_,by omega,hbal,live_join (live_join hl h2) h3⟩
  · have hh : h=2*v+1 := by omega
    rw [hh] at hl h2
    have h3 := finish_odd a v [3*(q+2)] (by unfold a; omega)
    have hbal : BalancedPair (a+v) (3*(q+2)+3*(v+2)) := by
      unfold BalancedPair at *
      omega
    exact ⟨_,_,_,by omega,hbal,live_join (live_join hl h2) h3⟩

/-- Refine the previous whole-pair obligation by eliminating bottom 11. -/
def ResidualBalancedClosureEleven : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) → m%16≠14 →
    (m%16≠6 ∨ (n/4)%2≠1) →
    (n%4≠0 ∨ m%4≠1 ∨ ((m-1)/4+n/4)%4≠0) →
    (m%16≠6 ∨ (13*(m/16)+6+3*(n/4+n%4/2))%4≠1) →
    m%16≠11 → Affine.PairReturn n m

theorem residual_even_six_of_eleven (hc : ResidualBalancedClosureEleven) :
    ResidualBalancedClosureEvenSix := by
  intro n m hb hn hm ha h14 h6 htr hB
  by_cases h11 : m%16=11
  · exact balanced_bottom_eleven_return n m hb hn h11
  · exact hc n m hb hn hm ha h14 h6 htr hB h11

theorem never_of_residual_eleven (hc : ResidualBalancedClosureEleven)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_residual_even_six (residual_even_six_of_eleven hc) m hm

#print axioms pair_bottom_three_prefix
#print axioms balanced_bottom_eleven_return
#print axioms never_of_residual_eleven
end BB6Coverage.Agent47H081
