import H081HardOne

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Two even sweeps with bottom 2 modulo 4 expose a unary block.
The parameter u+1 is the number of contractions before exposure. -/
theorem pair_even_bottom_two_prefix (h u : Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,4*u+6])
      (sect (List.replicate (h+1) 1) 1 [u+5,3*(u+2)]) := by
  let W := List.replicate (h+1) 1
  let V := List.replicate (2*(u+1)) 1 ++ 0::W
  have h1 := sect_gap1_even h 0 [] [4*u+6]
  rw [← List.replicate_succ'] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [2*h+2,4*u+6] 1 1)) (zeq_refl _) h1
  have h2 := sect_gap1_even (2*(u+1)) 0 (0::W) []
  rw [show 2*(2*(u+1))+2=4*u+6 by omega,ones_prefix_one] at h2
  have h3 := sect_reset_blank_zero 0 (1::V)
  have h3' := live_adjust (zeq_trans (zeq_symm (sect_blank_gap _ 3)) (sect_blank_gap _ 1))
    (zeq_refl _) h3
  have h4 := sect_gap2 1 3 V []
  have h5 := sect_reset_pairs_any 4 (u+1) (0::W) []
  have h6 := reset_out_live (4+(u+1)) 0 W (boostRuns (u+1) [])
  have h6' : LiveAt (8+(4+(u+1))+0) (sect ((4+(u+1))::0::W) 3 (boostRuns (u+1) []))
      (sect W 1 [u+5,3*(u+2)]) := by
    simpa only [boostRuns,show u+1≠0 by omega,ite_false,resetOut,show 4+(u+1)≠0 by omega,show u+5≠0 by omega,
      Section.encode,show 4+(u+1)=u+5 by omega,show 3*(u+1)+3=3*(u+2) by omega,Nat.zero_add] using h6
  have hj := live_join (live_join (live_join (live_join (live_join h1' h2) h3') h4) h5) h6'
  exact ⟨_,by omega,hj⟩

/-- Even first run and bottom 14 modulo 16: the exposed leading
run is 3 modulo 4, so the accepted odd burst absorbs its inserted 2. -/
theorem balanced_bottom_fourteen_return (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=14) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  let h := n/2-1
  let q := m/16
  have hn' : n=2*h+2 := by unfold BalancedPair at hb; omega
  have hm' : m=16*q+14 := by omega
  obtain ⟨t,ht,hl⟩ := pair_even_bottom_two_prefix h (4*q+2)
  rw [show 4*(4*q+2)+6=m by omega,← hn',
    show (4*q+2)+5=4*(q+1)+3 by omega,
    show 3*((4*q+2)+2)= (12*(q+1)-1)+1 by omega,
    List.replicate_succ] at hl
  have h2 := sect_odd_burst_three (q+1) (12*(q+1)-1) (List.replicate h 1) []
  rw [show (12*(q+1)-1)+(q+1)+2=13*(q+1)+1 by omega] at h2
  simp only [boostRuns,show q+1+1≠0 by omega,ite_false] at h2
  let a := 13*(q+1)+1
  let v := h/2
  by_cases he : h%2=0
  · have hh : h=2*v := by omega
    rw [hh] at hl h2
    have h3 := finish_even a v [3*(q+1+1)] (by unfold a; omega)
    have hbal : BalancedPair (a+v) (3*(q+1+1)+3*(v+1)) := by
      unfold BalancedPair at *
      omega
    exact ⟨_,_,_,by omega,hbal,live_join (live_join hl h2) h3⟩
  · have hh : h=2*v+1 := by omega
    rw [hh] at hl h2
    have h3 := finish_odd a v [3*(q+1+1)] (by unfold a; omega)
    have hbal : BalancedPair (a+v) (3*(q+1+1)+3*(v+2)) := by
      unfold BalancedPair at *
      omega
    exact ⟨_,_,_,by omega,hbal,live_join (live_join hl h2) h3⟩

/-- The remaining obligation excludes the entire 14 modulo 16 sector. -/
def ResidualBalancedClosure14 : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) → m%16≠14 →
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b])

theorem residual_of_fourteen (hc : ResidualBalancedClosure14) : ResidualBalancedClosure := by
  intro n m h hn hm ha
  by_cases ht : m%16=14
  · exact balanced_bottom_fourteen_return n m h hn ht
  · exact hc n m h hn hm ha ht

theorem never_of_residual_fourteen (hc : ResidualBalancedClosure14)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_residual_balanced_closure (residual_of_fourteen hc) m hm

#print axioms pair_even_bottom_two_prefix
#print axioms balanced_bottom_fourteen_return
#print axioms never_of_residual_fourteen
end BB6Coverage.Agent47H081
