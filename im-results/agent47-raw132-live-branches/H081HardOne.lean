import H081BalancedRoot
import H081Feeder

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- For even first run and bottom 1 modulo 4, erase the intermediate
separator and retain exactly one unary block. -/
theorem pair_odd_bottom_prefix (h u : Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,4*u+5])
      (sect ((u+1)::List.replicate (h+1) 1) 3 [2+3*(u+1),3]) := by
  let W := List.replicate (h+1) 1
  let U := List.replicate (2*u+2) 1 ++ 0::W
  have h1 := sect_gap1_even h 0 [] [4*u+5]
  rw [← List.replicate_succ'] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [2*h+2,4*u+5] 1 1)) (zeq_refl _) h1
  have h2 := sect_gap1_odd_end (2*u+2) 0 (0::W)
  rw [show 2*(2*u+2)+1=4*u+5 by omega,ones_prefix_one] at h2
  have h3 := sect_reset_blank 1 0 (1::U)
  have h3' := live_adjust (zeq_symm (sect_blank_gap _ 3)) (zeq_refl _) h3
  have h4 := sect_gap1_odd_inner 0 2 1 U []
  have h5 := sect_reset_blank 2 2 U
  have h6 := sect_reset_pairs 1 u 2 (1::0::W) [3]
  have h6' : LiveAt (pairCost 1 u) (sect U 3 [2,3])
      (sect ((1+u)::1::0::W) 3 [2+3*u,3]) := by
    have he : U=1::(List.replicate (2*u) 1 ++ 1::0::W) := by
      unfold U
      rw [show 2*u+2=(2*u+1)+1 by omega,List.replicate_succ,List.replicate_succ',List.cons_append,
        List.append_assoc,List.singleton_append]
    rw [he]
    exact h6
  have h7 := sect_reset_pair (1+u) 0 (2+3*u) W [3]
  have h7' : LiveAt (9+6*(1+u)) (sect ((1+u)::1::0::W) 3 [2+3*u,3])
      (sect ((u+1)::W) 3 [2+3*(u+1),3]) := by
    simpa only [Nat.add_zero,show 1+u=u+1 by omega,show 2+3*u+3=2+3*(u+1) by omega] using h7
  have hj := live_join (live_join (live_join (live_join (live_join (live_join h1' h2) h3') h4) h5) h6') h7'
  refine ⟨(6*h+5)+(6*(2*u+2)+4)+9+16+12+pairCost 1 u+(9+6*(1+u)),by omega,?_⟩
  exact hj

theorem triple_odd_one (q d : Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [4*q+1,3*(4*q+1)+d,3])
      (sect [] 1 [13*q+d+2,3*(q+3)]) := by
  let b := 3*(4*q+1)+d-1
  have hb : 0<b := by omega
  have he : b+1=3*(4*q+1)+d := by omega
  have h1 := sect_gap1_odd_inner (2*q) b 0 [] [3]
  rw [show 2*(2*q)+1=4*q+1 by omega,← List.replicate_succ',he] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [4*q+1,3*(4*q+1)+d,3] 1 1)) (zeq_refl _) h1
  have h := live_join h1' (finish_odd b q [3] hb)
  refine ⟨6*(2*q)+6+5*b+(pairCost b q+(9+6*(b+q))+(8+b+q)),by omega,?_⟩
  simpa only [boostRuns,show b+q=13*q+d+2 by omega,show 3+3*(q+2)=3*(q+3) by omega] using h

theorem triple_odd_three (q d : Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [4*q+3,3*(4*q+3)+d,3])
      (sect [] 1 [13*q+d+9,3*(q+3)]) := by
  let b := 3*(4*q+3)+d-1
  have hb : 0<b := by omega
  have he : b+1=3*(4*q+3)+d := by omega
  have h1 := sect_gap1_odd_inner (2*q+1) b 0 [] [3]
  rw [show 2*(2*q+1)+1=4*q+3 by omega,← List.replicate_succ',
      show 2*q+1+1=2*(q+1) by omega,he] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] [4*q+3,3*(4*q+3)+d,3] 1 1)) (zeq_refl _) h1
  have h := live_join h1' (finish_even b (q+1) [3] hb)
  refine ⟨6*(2*q+1)+6+5*b+(pairCost b (q+1)+(8+b+(q+1))),by omega,?_⟩
  simpa only [boostRuns,show b+(q+1)=13*q+d+9 by omega,show 3+3*(q+1+1)=3*(q+3) by omega] using h

theorem balanced_triple_odd (n d : Nat) (hn : n%2=1) (hd : d≤8)
    (hm : 100≤4*n+d+3) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,3*n+d,3]) (sect [] 1 [a,b]) := by
  let q := n/4
  by_cases hn' : n%4=1
  · have he : n=4*q+1 := by omega
    rw [he]
    obtain ⟨t,ht,hl⟩ := triple_odd_one q d
    refine ⟨t,_,_,ht,?_,hl⟩
    unfold BalancedPair; omega
  · have he : n=4*q+3 := by omega
    rw [he]
    obtain ⟨t,ht,hl⟩ := triple_odd_three q d
    refine ⟨t,_,_,ht,?_,hl⟩
    unfold BalancedPair; omega

/-- This hard branch reduces to the proved odd triple return exactly
when the new leading run is odd. -/
theorem balanced_bottom_one_return (n m : Nat) (h : BalancedPair n m)
    (hn : n%2=0) (hm : m%4=1)
    (ha : ((m-1)/4+n/4)%2=1) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  let k := n/2-1
  let u := m/4-1
  let v := (k+1)/2
  let A := u+1+v
  have hn' : n=2*k+2 := by unfold BalancedPair at h; omega
  have hm' : m=4*u+5 := by unfold BalancedPair at h; omega
  have ha' : A%2=1 := by omega
  obtain ⟨t,ht,hl⟩ := pair_odd_bottom_prefix k u
  rw [← hn',← hm'] at hl
  by_cases hk : (k+1)%2=0
  · have he : k+1=2*v := by omega
    rw [he] at hl
    have h2 := finish_even (u+1) v [2+3*(u+1),3] (by omega)
    have h2' : LiveAt (pairCost (u+1) v+(8+(u+1)+v))
        (sect ((u+1)::List.replicate (2*v) 1) 3 [2+3*(u+1),3])
        (sect [] 1 [A,3*A+5,3]) := by
      simpa only [boostRuns,show 2+3*(u+1)+3*(v+1)=3*A+5 by omega,A] using h2
    have hmass : 100≤4*A+5+3 := by unfold BalancedPair at h; omega
    obtain ⟨d,a,b,hd,hb,h3⟩ := balanced_triple_odd A 5 ha' (by decide) hmass
    exact ⟨t+(pairCost (u+1) v+(8+(u+1)+v))+d,a,b,by omega,hb,
      live_join (live_join hl h2') h3⟩
  · have he : k+1=2*v+1 := by omega
    rw [he] at hl
    have h2 := finish_odd (u+1) v [2+3*(u+1),3] (by omega)
    have h2' : LiveAt (pairCost (u+1) v+(9+6*((u+1)+v))+(8+(u+1)+v))
        (sect ((u+1)::List.replicate (2*v+1) 1) 3 [2+3*(u+1),3])
        (sect [] 1 [A,3*A+8,3]) := by
      simpa only [boostRuns,show 2+3*(u+1)+3*(v+2)=3*A+8 by omega,A] using h2
    have hmass : 100≤4*A+8+3 := by unfold BalancedPair at h; omega
    obtain ⟨d,a,b,hd,hb,h3⟩ := balanced_triple_odd A 8 ha' (by decide) hmass
    exact ⟨t+(pairCost (u+1) v+(9+6*((u+1)+v))+(8+(u+1)+v))+d,a,b,
      by omega,hb,live_join (live_join hl h2') h3⟩

/-- Refined residual closure excludes the newly settled bottom-one branch. -/
def ResidualBalancedClosure : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) →
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b])

theorem hard_of_residual (hc : ResidualBalancedClosure) : HardBalancedClosure := by
  intro n m h hn hm
  by_cases hm1 : m%4=1
  · by_cases ha : ((m-1)/4+n/4)%2=1
    · exact balanced_bottom_one_return n m h hn hm1 ha
    · exact hc n m h hn hm (Or.inr ha)
  · exact hc n m h hn hm (Or.inl hm1)

theorem never_of_residual_balanced_closure (hc : ResidualBalancedClosure)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_hard_balanced_closure (hard_of_residual hc) m hm

#print axioms never_of_residual_balanced_closure
#print axioms hard_of_residual

#print axioms balanced_bottom_one_return

#print axioms pair_odd_bottom_prefix
#print axioms balanced_triple_odd
end BB6Coverage.Agent47H081
