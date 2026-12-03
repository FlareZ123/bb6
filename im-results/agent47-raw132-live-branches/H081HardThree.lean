import H081HardEleven

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Uniform unary normalization into a triple, for every even n≥4.
This is shared by the bottom 3 and 6 mod 16 cases. -/
theorem unary_reset_triple (n b c : Nat) (hn : n%2=0) (hpos : 4≤n) :
    ∃ t, 0<t ∧ LiveAt t (sect (List.replicate (n/2-1) 1) 3 [b,c])
      (sect [] 1 [n/4,b+3*(n/4+n%4/2),c]) := by
  let v := n/4
  let j := v-1
  have hv : 0<v := by omega
  by_cases hn4 : n%4=0
  · have hh : n/2-1=2*j+1 := by omega
    rw [hh,List.replicate_succ]
    have h2 := finish_even 1 j [b,c] (by decide)
    refine ⟨pairCost 1 j+(8+1+j),?_,?_⟩
    · omega
    · simpa only [boostRuns,show 1+j=v by omega,show j+1=v by omega,
        hn4,Nat.zero_div,Nat.add_zero,v] using h2
  · have hh : n/2-1=2*j+2 := by omega
    rw [hh,List.replicate_succ]
    have h2 := finish_odd 1 j [b,c] (by decide)
    refine ⟨pairCost 1 j+(9+6*(1+j))+(8+1+j),?_,?_⟩
    · omega
    · simpa only [boostRuns,show 1+j=v by omega,show j+2=v+1 by omega,
        show n%4/2=1 by omega,v] using h2

/-- Bottom 3 mod 16 enters the same unary reset structure as bottom 6,
but the second run is two smaller. -/
theorem bottom_three_triple (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=3) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [n,m])
      (sect [] 1 [n/4,13*(m/16)+4+3*(n/4+n%4/2),3*(m/16+2)]) := by
  let h := n/2-1
  let q := m/16
  have hn' : n=2*h+2 := by unfold BalancedPair at hb; omega
  have hq : 0<q := by unfold BalancedPair at hb; omega
  obtain ⟨t,ht,hl⟩ := pair_bottom_three_prefix h (4*q-1)
  rw [show 4*(4*q-1)+7=m by omega,← hn',
    show 4*q-1+2=4*q+1 by omega,
    show 3*(4*q+1)+2=(12*q+4)+1 by omega,List.replicate_succ] at hl
  have h2 := sect_odd_burst_one q (12*q+4) (List.replicate h 1) [3] (by omega)
  rw [show 12*q+4+q=13*q+4 by omega] at h2
  simp only [boostRuns,show 3+3*(q+1)=3*(q+2) by omega] at h2
  obtain ⟨d,hd,h3⟩ := unary_reset_triple n (13*q+4) (3*(q+2)) hn
    (by unfold BalancedPair at hb; omega)
  exact ⟨_,by omega,live_join (live_join hl h2) h3⟩

/-- Two disjoint subfamilies of bottom 3 mod 16 return to P:
odd new leading run, or middle run one mod four. -/
theorem balanced_bottom_three_return (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=3)
    (hc : (n/4)%2=1 ∨ (13*(m/16)+4+3*(n/4+n%4/2))%4=1) :
    Affine.PairReturn n m := by
  let v := n/4
  let B := 13*(m/16)+4+3*(v+n%4/2)
  let C := 3*(m/16+2)
  obtain ⟨t,ht,h1⟩ := bottom_three_triple n m hb hn hm
  unfold Affine.PairReturn
  by_cases hv : v%2=1
  · obtain ⟨u,hu,h2⟩ := triple_odd_return_general v B C hv (by unfold B; omega)
    have hbal : BalancedPair (B-1+v/4+(if v%4=3 then 1 else 0))
        (C+3*(v/4+2)) := by
      unfold BalancedPair at *
      unfold B C v
      split <;> omega
    exact ⟨_,_,_,by omega,hbal,live_join h1 h2⟩
  · have hB : B%4=1 := hc.resolve_left hv
    obtain ⟨u,hu,h2⟩ := triple_even_one_return v B C
      (by unfold v; unfold BalancedPair at hb; omega) (by omega) hB (by unfold C; omega)
    have hbal : BalancedPair (C-1+B/4+v/4) (3*(B/4+v/4+2+v%4/2)) := by
      unfold BalancedPair at *
      unfold B C v
      omega
    exact ⟨_,_,_,by omega,hbal,live_join h1 h2⟩

def ResidualBalancedClosureThree : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) → m%16≠14 →
    (m%16≠6 ∨ (n/4)%2≠1) →
    (n%4≠0 ∨ m%4≠1 ∨ ((m-1)/4+n/4)%4≠0) →
    (m%16≠6 ∨ (13*(m/16)+6+3*(n/4+n%4/2))%4≠1) →
    m%16≠11 →
    (m%16≠3 ∨ ((n/4)%2≠1 ∧ (13*(m/16)+4+3*(n/4+n%4/2))%4≠1)) →
    Affine.PairReturn n m

theorem residual_eleven_of_three (hc : ResidualBalancedClosureThree) :
    ResidualBalancedClosureEleven := by
  intro n m hb hn hm ha h14 h6 htr hB h11
  by_cases h3 : m%16=3
  · by_cases hcase : (n/4)%2=1 ∨ (13*(m/16)+4+3*(n/4+n%4/2))%4=1
    · exact balanced_bottom_three_return n m hb hn h3 hcase
    · exact hc n m hb hn hm ha h14 h6 htr hB h11
        (Or.inr ⟨fun h => hcase (Or.inl h),fun h => hcase (Or.inr h)⟩)
  · exact hc n m hb hn hm ha h14 h6 htr hB h11 (Or.inl h3)

theorem never_of_residual_three (hc : ResidualBalancedClosureThree)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_residual_eleven (residual_eleven_of_three hc) m hm

#print axioms unary_reset_triple
#print axioms bottom_three_triple
#print axioms balanced_bottom_three_return
#print axioms never_of_residual_three
end BB6Coverage.Agent47H081
