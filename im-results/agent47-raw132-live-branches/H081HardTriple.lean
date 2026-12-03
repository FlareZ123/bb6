import H081HardSix

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Two sweeps erase the intervening separator when the middle run is
one modulo four. This holds with an arbitrary positive last run. -/
theorem triple_even_one_prefix (h q c : Nat) (hc : 0<c) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,4*q+1,c+1])
      (sect ((c+q)::List.replicate (h+1) 1) 3 [3*(q+1)]) := by
  let W := List.replicate (h+1) 1
  have h1 := sect_gap1_even h 0 [] [4*q+1,c+1]
  rw [← List.replicate_succ'] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [2*h+2,4*q+1,c+1] 1 1)) (zeq_refl _) h1
  have h2 := sect_gap1_odd_inner (2*q) c 0 (0::W) []
  rw [show 2*(2*q)+1=4*q+1 by omega] at h2
  have h3 := sect_reset_pairs_any c q (1::0::W) []
  have h4 := sect_reset_pair_any (c+q) 0 W (boostRuns q [])
  rw [Nat.add_zero,boostRuns_succ] at h4
  have hj := live_join (live_join (live_join h1' h2) h3) h4
  refine ⟨6*h+5+(6*(2*q)+6+5*c)+pairCost c q+(9+6*(c+q)),by omega,?_⟩
  simpa only [boostRuns,show q+1≠0 by omega,ite_false,W] using hj

/-- In particular the entire d=5, leading multiple-of-four normalized
triple returns to a balanced pair if its mass is at least 100. -/
theorem balanced_triple_five_four (v : Nat) (hv : 0<v) (hm : 100≤16*v+8) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [4*v,12*v+5,3]) (sect [] 1 [a,b]) := by
  obtain ⟨t,ht,hl⟩ := triple_even_one_prefix (2*v-1) (3*v+1) 2 (by decide)
  rw [show 2*(2*v-1)+2=4*v by omega,show 4*(3*v+1)+1=12*v+5 by omega,
    show 2*v-1+1=2*v by omega] at hl
  have h2 := finish_even (2+(3*v+1)) v [3*(3*v+1+1)] (by omega)
  have hj := live_join hl h2
  have hbal : BalancedPair (4*v+3) (12*v+9) := by
    unfold BalancedPair; omega
  refine ⟨t+(pairCost (2+(3*v+1)) v+(8+(2+(3*v+1))+v)),4*v+3,12*v+9,by omega,hbal,?_⟩
  simpa only [boostRuns,show 2+(3*v+1)+v=4*v+3 by omega,
    show 3*(3*v+1+1)+3*(v+1)=12*v+9 by omega] using hj

/-- For bottom one and first run divisible by four, the normalized
leading multiple-of-four case now also closes. -/
theorem balanced_bottom_one_four (n m : Nat) (hb : BalancedPair n m)
    (hn : n%4=0) (hm : m%4=1) (ha : ((m-1)/4+n/4)%4=0) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  let k := n/2-1
  let u := m/4-1
  let v := n/4
  let A := u+1+v
  let w := A/4
  have hn' : n=2*k+2 := by unfold BalancedPair at hb; omega
  have hm' : m=4*u+5 := by unfold BalancedPair at hb; omega
  have hv : k+1=2*v := by omega
  have ha' : A=4*w := by omega
  obtain ⟨t,ht,hl⟩ := pair_odd_bottom_prefix k u
  rw [← hn',← hm',hv] at hl
  have h2 := finish_even (u+1) v [2+3*(u+1),3] (by omega)
  have h2' : LiveAt (pairCost (u+1) v+(8+(u+1)+v))
      (sect ((u+1)::List.replicate (2*v) 1) 3 [2+3*(u+1),3])
      (sect [] 1 [A,3*A+5,3]) := by
    simpa only [boostRuns,show 2+3*(u+1)+3*(v+1)=3*A+5 by omega,A] using h2
  rw [ha',show 3*(4*w)+5=12*w+5 by omega] at h2'
  obtain ⟨d,a,b,hd,hbal,h3⟩ := balanced_triple_five_four w (by unfold BalancedPair at hb; omega)
    (by unfold BalancedPair at hb; omega)
  exact ⟨_,a,b,by omega,hbal,live_join (live_join hl h2') h3⟩

def ResidualBalancedClosureTriple : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) → m%16≠14 →
    (m%16≠6 ∨ (n/4)%2≠1) →
    (n%4≠0 ∨ m%4≠1 ∨ ((m-1)/4+n/4)%4≠0) →
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b])

theorem residual_six_of_triple (hc : ResidualBalancedClosureTriple) : ResidualBalancedClosureSix := by
  intro n m h hn hm ha h14 h6
  by_cases hn4 : n%4=0
  · by_cases hm1 : m%4=1
    · by_cases ha4 : ((m-1)/4+n/4)%4=0
      · exact balanced_bottom_one_four n m h hn4 hm1 ha4
      · exact hc n m h hn hm ha h14 h6 (Or.inr (Or.inr ha4))
    · exact hc n m h hn hm ha h14 h6 (Or.inr (Or.inl hm1))
  · exact hc n m h hn hm ha h14 h6 (Or.inl hn4)

theorem never_of_residual_triple (hc : ResidualBalancedClosureTriple)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_residual_six (residual_six_of_triple hc) m hm

#print axioms triple_even_one_prefix
#print axioms balanced_triple_five_four
#print axioms balanced_bottom_one_four
#print axioms never_of_residual_triple
end BB6Coverage.Agent47H081
