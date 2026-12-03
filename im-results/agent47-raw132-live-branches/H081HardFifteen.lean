import H081HardThree

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- At bottom 15 mod 16 the first carrier contraction erases its
separator. Its inserted marked digit is in an absorbed slot, leaving
exactly one positive unary word and two right runs. -/
theorem bottom_fifteen_reset (h w : Nat) (hw : 0<w) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,16*w-1])
      (sect ((4*w+1)::List.replicate h 1) 3 [12*w+4,6]) := by
  let F := List.replicate h false
  let Q := List.replicate (2*w-1) 1 ++ 2::List.replicate h 1
  obtain ⟨t,ht,h1⟩ := pair_bottom_three_prefix h (4*w-2)
  rw [show 4*(4*w-2)+7=16*w-1 by omega,show 4*w-2+2=4*w by omega,
    List.replicate_succ] at h1
  have h1' : LiveAt t (sect [] 1 [2*h+2,16*w-1]) (carrierState (2*(2*w)) .small F) := by
    simpa only [carrierState,flags_unary,CarrierKind.d,CarrierKind.e,F,
      show 2*(2*w)=4*w by omega] using h1
  obtain ⟨d,hd,h2⟩ := carrier_prefix (2*w) .small F (by omega)
  have h2' : LiveAt d (carrierState (2*(2*w)) .small F)
      (sect (List.replicate (2*(3*w-1)+2) 1 ++ 0::Q) 3 [4,6]) := by
    simpa only [CarrierKind.d,CarrierKind.next,flags_insert,flags_unary,F,Q,
      show 3*(2*w)+2/2-1=2*(3*w-1)+2 by omega] using h2
  obtain ⟨e,he,h3⟩ := carrier_erase (3*w-1) 4 Q
  have h3' : LiveAt e (sect (List.replicate (2*(3*w-1)+2) 1 ++ 0::Q) 3 [4,6])
      (sect ((3*w)::Q) 3 [4+9*w,6]) := by
    simpa only [show 3*w-1+1=3*w by omega,show 4+3*(3*w)=4+9*w by omega] using h3
  have h4 := sect_reset_pairs (3*w) (w-1) (4+9*w) (1::2::List.replicate h 1) [6]
  have hQ : Q=List.replicate (2*(w-1)) 1 ++ 1::2::List.replicate h 1 := by
    unfold Q
    rw [show 2*w-1=2*(w-1)+1 by omega,List.replicate_succ',List.append_assoc,List.singleton_append]
  have h4' : LiveAt (pairCost (3*w) (w-1)) (sect ((3*w)::Q) 3 [4+9*w,6])
      (sect ((4*w-1)::1::2::List.replicate h 1) 3 [12*w+1,6]) := by
    simpa only [hQ,show 3*w+(w-1)=4*w-1 by omega,
      show 4+9*w+3*(w-1)=12*w+1 by omega] using h4
  have h5 := sect_reset_pair (4*w-1) 2 (12*w+1) (List.replicate h 1) [6]
  rw [show 4*w-1+2=4*w+1 by omega,show 12*w+1+3=12*w+4 by omega] at h5
  refine ⟨_,?_,live_join (live_join (live_join (live_join h1' h2') h3') h4') h5⟩
  omega

/-- All bottom-fifteen pairs have this exact depth-three renewal. -/
theorem bottom_fifteen_triple (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=15) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [n,m])
      (sect [] 1 [4*(m/16+1)+n/4+n%4/2,12*(m/16+1)+3*(n/4)+7,6]) := by
  let h := n/2-1
  let w := m/16+1
  let v := n/4
  have hv : 0<v := by unfold BalancedPair at hb; omega
  have hn' : 2*h+2=n := by unfold BalancedPair at hb; omega
  have hm' : 16*w-1=m := by omega
  obtain ⟨t,ht,h1⟩ := bottom_fifteen_reset h w (by unfold w; omega)
  rw [hn',hm'] at h1
  by_cases hn4 : n%4=0
  · have hh : h=2*(v-1)+1 := by omega
    rw [hh] at h1
    have h2 := finish_odd (4*w+1) (v-1) [12*w+4,6] (by omega)
    have h2' : LiveAt (pairCost (4*w+1) (v-1)+(9+6*(4*w+1+(v-1)))+(8+4*w+1+(v-1)))
        (sect ((4*w+1)::List.replicate (2*(v-1)+1) 1) 3 [12*w+4,6])
        (sect [] 1 [4*w+v,12*w+3*v+7,6]) := by
      -- The actual cost expression is kept in the source lemma's association.
      simpa only [boostRuns,show 4*w+1+(v-1)=4*w+v by omega,
        show 12*w+4+3*(v-1+2)=12*w+3*v+7 by omega,
        Nat.add_assoc] using h2
    exact ⟨t+(pairCost (4*w+1) (v-1)+(9+6*(4*w+1+(v-1)))+(8+4*w+1+(v-1))),by omega,
      by simpa only [w,v,hn4,Nat.zero_div,Nat.add_zero] using live_join h1 h2'⟩
  · have hh : h=2*v := by omega
    rw [hh] at h1
    have h2 := finish_even (4*w+1) v [12*w+4,6] (by omega)
    have h2' : LiveAt (pairCost (4*w+1) v+(8+(4*w+1)+v))
        (sect ((4*w+1)::List.replicate (2*v) 1) 3 [12*w+4,6])
        (sect [] 1 [4*w+v+1,12*w+3*v+7,6]) := by
      simpa only [boostRuns,show 4*w+1+v=4*w+v+1 by omega,
        show 12*w+4+3*(v+1)=12*w+3*v+7 by omega] using h2
    exact ⟨t+(pairCost (4*w+1) v+(8+(4*w+1)+v)),by omega,
      by simpa only [w,v,show n%4/2=1 by omega] using live_join h1 h2'⟩

/-- Direct return whenever the normalized triple is odd-first or its
middle run is one mod four. -/
theorem balanced_bottom_fifteen_return (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=15)
    (hc : (4*(m/16+1)+n/4+n%4/2)%2=1 ∨ (12*(m/16+1)+3*(n/4)+7)%4=1) :
    Affine.PairReturn n m := by
  let A := 4*(m/16+1)+n/4+n%4/2
  let B := 12*(m/16+1)+3*(n/4)+7
  obtain ⟨t,ht,h1⟩ := bottom_fifteen_triple n m hb hn hm
  unfold Affine.PairReturn
  by_cases hA : A%2=1
  · obtain ⟨u,hu,h2⟩ := triple_odd_return_general A B 6 hA (by unfold B; omega)
    have hbal : BalancedPair (B-1+A/4+(if A%4=3 then 1 else 0)) (6+3*(A/4+2)) := by
      unfold BalancedPair at *
      unfold A B
      split <;> omega
    exact ⟨_,_,_,by omega,hbal,live_join h1 h2⟩
  · have hB : B%4=1 := hc.resolve_left hA
    obtain ⟨u,hu,h2⟩ := triple_even_one_return A B 6 (by unfold A; omega) (by omega) hB (by decide)
    have hbal : BalancedPair (6-1+B/4+A/4) (3*(B/4+A/4+2+A%4/2)) := by
      unfold BalancedPair at *
      unfold A B
      omega
    exact ⟨_,_,_,by omega,hbal,live_join h1 h2⟩

def ResidualBalancedClosureFifteen : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    (m%4≠1 ∨ ((m-1)/4+n/4)%2≠1) → m%16≠14 →
    (m%16≠6 ∨ (n/4)%2≠1) →
    (n%4≠0 ∨ m%4≠1 ∨ ((m-1)/4+n/4)%4≠0) →
    (m%16≠6 ∨ (13*(m/16)+6+3*(n/4+n%4/2))%4≠1) →
    m%16≠11 →
    (m%16≠3 ∨ ((n/4)%2≠1 ∧ (13*(m/16)+4+3*(n/4+n%4/2))%4≠1)) →
    (m%16≠15 ∨ ((4*(m/16+1)+n/4+n%4/2)%2≠1 ∧ (12*(m/16+1)+3*(n/4)+7)%4≠1)) →
    Affine.PairReturn n m

theorem residual_three_of_fifteen (hc : ResidualBalancedClosureFifteen) :
    ResidualBalancedClosureThree := by
  intro n m hb hn hm ha h14 h6 htr hB h11 h3
  by_cases h15 : m%16=15
  · by_cases hcase : (4*(m/16+1)+n/4+n%4/2)%2=1 ∨ (12*(m/16+1)+3*(n/4)+7)%4=1
    · exact balanced_bottom_fifteen_return n m hb hn h15 hcase
    · exact hc n m hb hn hm ha h14 h6 htr hB h11 h3
        (Or.inr ⟨fun h => hcase (Or.inl h),fun h => hcase (Or.inr h)⟩)
  · exact hc n m hb hn hm ha h14 h6 htr hB h11 h3 (Or.inl h15)

theorem never_of_residual_fifteen (hc : ResidualBalancedClosureFifteen)
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_residual_three (residual_three_of_fifteen hc) m hm

#print axioms bottom_fifteen_reset
#print axioms bottom_fifteen_triple
#print axioms balanced_bottom_fifteen_return
#print axioms never_of_residual_fifteen
end BB6Coverage.Agent47H081
