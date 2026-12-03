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
  have h5 := reset_two 2 U [] (by decide)
  have h5' : LiveAt 12 (sect [2,2] 3 []) (sect [] 3 [2,3]) := reset_two 2 [] [] (by decide)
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

#print axioms pair_odd_bottom_prefix
#print axioms balanced_triple_odd
end BB6Coverage.Agent47H081
