import H081HardFourteen

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Odd-first return from a triple, retaining arbitrary bottom run. -/
theorem triple_odd_return_general (v b c : Nat) (hv : v%2=1) (hb : 1<b) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [v,b,c])
      (sect [] 1 [b-1+v/4+(if v%4=3 then 1 else 0),c+3*(v/4+2)]) := by
  let q := v/4
  let m := b-1
  have hm : 0<m := by omega
  have he : b=m+1 := by omega
  by_cases hv1 : v%4=1
  · have hq : v=4*q+1 := by omega
    have h1 := sect_gap1_odd_inner (2*q) m 0 [] [c]
    rw [show 2*(2*q)+1=4*q+1 by omega,← List.replicate_succ'] at h1
    have h1' := live_adjust (zeq_symm (sect_pad_left [] [4*q+1,m+1,c] 1 1)) (zeq_refl _) h1
    have h := live_join h1' (finish_odd m q [c] hm)
    refine ⟨6*(2*q)+6+5*m+(pairCost m q+(9+6*(m+q))+(8+m+q)),by omega,?_⟩
    rw [if_neg (by omega : ¬v%4=3),Nat.add_zero]
    simpa only [boostRuns,← he,← hq,q,m,Nat.add_zero] using h
  · have hq : v=4*q+3 := by omega
    have h1 := sect_gap1_odd_inner (2*q+1) m 0 [] [c]
    rw [show 2*(2*q+1)+1=4*q+3 by omega,← List.replicate_succ',
        show 2*q+1+1=2*(q+1) by omega] at h1
    have h1' := live_adjust (zeq_symm (sect_pad_left [] [4*q+3,m+1,c] 1 1)) (zeq_refl _) h1
    have h := live_join h1' (finish_even m (q+1) [c] hm)
    refine ⟨6*(2*q+1)+6+5*m+(pairCost m (q+1)+(8+m+(q+1))),by omega,?_⟩
    simp only [show v%4=3 by omega,ite_true]
    simpa only [boostRuns,← he,← hq,show q+1+1=q+2 by omega,Nat.add_assoc,q,m] using h

/-- The even-bottom six branch reaches a unary reset with two right runs. -/
theorem bottom_six_prefix (h q : Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,16*q+6])
      (sect (List.replicate h 1) 3 [13*q+6,3*(q+2)]) := by
  obtain ⟨t,ht,hl⟩ := pair_even_bottom_two_prefix h (4*q)
  rw [show 4*(4*q)+6=16*q+6 by omega,show 4*q+5=4*(q+1)+1 by omega,
    show 3*(4*q+2)=(12*q+5)+1 by omega,List.replicate_succ] at hl
  have h2 := sect_odd_burst_one (q+1) (12*q+5) (List.replicate h 1) [] (by omega)
  rw [show 12*q+5+(q+1)=13*q+6 by omega] at h2
  simp only [boostRuns,show q+1+1≠0 by omega,ite_false,show q+1+1=q+2 by omega] at h2
  exact ⟨_,by omega,live_join hl h2⟩

/-- The unary reset normalizes to a triple with leading floor(n/4).
When this is odd the exact triple return closes the original pair. -/
theorem balanced_bottom_six_return (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=6) (hv : (n/4)%2=1) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  let h := n/2-1
  let q := m/16
  let v := n/4
  let j := v-1
  have hn' : n=2*h+2 := by unfold BalancedPair at hb; omega
  have hm' : m=16*q+6 := by omega
  have hvp : 0<v := by omega
  obtain ⟨t,ht,hl⟩ := bottom_six_prefix h q
  rw [← hn',← hm'] at hl
  by_cases hn4 : n%4=0
  · have hh : h=2*j+1 := by omega
    rw [hh,List.replicate_succ] at hl
    have h2 := finish_even 1 j [13*q+6,3*(q+2)] (by decide)
    have h2' : LiveAt (pairCost 1 j+(8+1+j))
        (sect (1::List.replicate (2*j) 1) 3 [13*q+6,3*(q+2)])
        (sect [] 1 [v,13*q+6+3*v,3*(q+2)]) := by
      simpa only [boostRuns,show 1+j=v by omega,show j+1=v by omega] using h2
    obtain ⟨d,hd,h3⟩ := triple_odd_return_general v (13*q+6+3*v) (3*(q+2)) hv (by omega)
    have hbal : BalancedPair (13*q+6+3*v-1+v/4+(if v%4=3 then 1 else 0))
        (3*(q+2)+3*(v/4+2)) := by
      unfold BalancedPair at *
      split <;> omega
    exact ⟨_,_,_,by omega,hbal,live_join (live_join hl h2') h3⟩
  · have hh : h=2*j+2 := by omega
    rw [hh,List.replicate_succ] at hl
    have h2 := finish_odd 1 j [13*q+6,3*(q+2)] (by decide)
    have h2' : LiveAt (pairCost 1 j+(9+6*(1+j))+(8+1+j))
        (sect (1::List.replicate (2*j+1) 1) 3 [13*q+6,3*(q+2)])
        (sect [] 1 [v,13*q+6+3*(v+1),3*(q+2)]) := by
      simpa only [boostRuns,show 1+j=v by omega,show j+2=v+1 by omega] using h2
    obtain ⟨d,hd,h3⟩ := triple_odd_return_general v (13*q+6+3*(v+1)) (3*(q+2)) hv (by omega)
    have hbal : BalancedPair (13*q+6+3*(v+1)-1+v/4+(if v%4=3 then 1 else 0))
        (3*(q+2)+3*(v/4+2)) := by
      unfold BalancedPair at *
      split <;> omega
    exact ⟨_,_,_,by omega,hbal,live_join (live_join hl h2') h3⟩

def ResidualBalancedClosureSix : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) → m%16≠14 →
    (m%16≠6 ∨ (n/4)%2≠1) →
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b])

theorem residual_fourteen_of_six (hc : ResidualBalancedClosureSix) : ResidualBalancedClosure14 := by
  intro n m h hn hm ha h14
  by_cases h6 : m%16=6
  · by_cases hv : (n/4)%2=1
    · exact balanced_bottom_six_return n m h hn h6 hv
    · exact hc n m h hn hm ha h14 (Or.inr hv)
  · exact hc n m h hn hm ha h14 (Or.inl h6)

theorem never_of_residual_six (hc : ResidualBalancedClosureSix)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_residual_fourteen (residual_fourteen_of_six hc) m hm

#print axioms triple_odd_return_general
#print axioms bottom_six_prefix
#print axioms balanced_bottom_six_return
#print axioms never_of_residual_six
end BB6Coverage.Agent47H081
