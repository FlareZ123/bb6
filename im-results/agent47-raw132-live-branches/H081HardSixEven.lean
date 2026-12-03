import H081HardTriple

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- All bottom-six pairs normalize to the same explicit triple,
without requiring the first run of the triple to be odd. -/
theorem bottom_six_triple (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=6) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [n,m])
      (sect [] 1 [n/4,13*(m/16)+6+3*(n/4+n%4/2),3*(m/16+2)]) := by
  let h := n/2-1
  let q := m/16
  let v := n/4
  let j := v-1
  have hn' : n=2*h+2 := by unfold BalancedPair at hb; omega
  have hm' : m=16*q+6 := by omega
  have hvp : 0<v := by unfold BalancedPair at hb; omega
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
    exact ⟨t+(pairCost 1 j+(8+1+j)),by omega,by simpa only [hn4,Nat.zero_div,Nat.add_zero,v,q] using live_join hl h2'⟩
  · have hh : h=2*j+2 := by omega
    rw [hh,List.replicate_succ] at hl
    have h2 := finish_odd 1 j [13*q+6,3*(q+2)] (by decide)
    have h2' : LiveAt (pairCost 1 j+(9+6*(1+j))+(8+1+j))
        (sect (1::List.replicate (2*j+1) 1) 3 [13*q+6,3*(q+2)])
        (sect [] 1 [v,13*q+6+3*(v+1),3*(q+2)]) := by
      simpa only [boostRuns,show 1+j=v by omega,show j+2=v+1 by omega] using h2
    exact ⟨t+(pairCost 1 j+(9+6*(1+j))+(8+1+j)),by omega,by simpa only [show n%4/2=1 by omega,v,q] using live_join hl h2'⟩

/-- Generic return for an even first run and a middle run congruent to
one mod four. The arithmetic result is separated from balance. -/
theorem triple_even_one_return (v b c : Nat) (hv : 0<v) (he : v%2=0)
    (hb : b%4=1) (hc : 1<c) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [v,b,c])
      (sect [] 1 [c-1+b/4+v/4,3*(b/4+v/4+2+v%4/2)]) := by
  let h := v/2-1
  let q := b/4
  let w := v/4
  have hv' : v=2*h+2 := by omega
  have hb' : b=4*q+1 := by omega
  have hc' : c=(c-1)+1 := by omega
  obtain ⟨t,ht,hl⟩ := triple_even_one_prefix h q (c-1) (by omega)
  rw [← hv',← hb',← hc'] at hl
  by_cases hv4 : v%4=0
  · have hh : h+1=2*w := by omega
    rw [hh] at hl
    have h2 := finish_even (c-1+q) w [3*(q+1)] (by omega)
    have h2' : LiveAt (pairCost (c-1+q) w+(8+(c-1+q)+w))
        (sect ((c-1+q)::List.replicate (2*w) 1) 3 [3*(q+1)])
        (sect [] 1 [c-1+q+w,3*(q+w+2)]) := by
      simpa only [boostRuns,show 3*(q+1)+3*(w+1)=3*(q+w+2) by omega] using h2
    exact ⟨t+(pairCost (c-1+q) w+(8+(c-1+q)+w)),by omega,by simpa only [hv4,Nat.zero_div,Nat.add_zero,q,w] using live_join hl h2'⟩
  · have hh : h+1=2*w+1 := by omega
    rw [hh] at hl
    have h2 := finish_odd (c-1+q) w [3*(q+1)] (by omega)
    have h2' : LiveAt (pairCost (c-1+q) w+(9+6*(c-1+q+w))+(8+(c-1+q)+w))
        (sect ((c-1+q)::List.replicate (2*w+1) 1) 3 [3*(q+1)])
        (sect [] 1 [c-1+q+w,3*(q+w+2+1)]) := by
      simpa only [boostRuns,show 3*(q+1)+3*(w+2)=3*(q+w+2+1) by omega] using h2
    exact ⟨t+(pairCost (c-1+q) w+(9+6*(c-1+q+w))+(8+(c-1+q)+w)),by omega,by simpa only [show v%4/2=1 by omega,q,w] using live_join hl h2'⟩

theorem balanced_bottom_six_even_one (n m : Nat) (hb : BalancedPair n m)
    (hn : n%2=0) (hm : m%16=6) (hv : (n/4)%2=0)
    (hB : (13*(m/16)+6+3*(n/4+n%4/2))%4=1) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  let v := n/4
  let B := 13*(m/16)+6+3*(n/4+n%4/2)
  let C := 3*(m/16+2)
  obtain ⟨t,ht,h1⟩ := bottom_six_triple n m hb hn hm
  obtain ⟨d,hd,h2⟩ := triple_even_one_return v B C (by unfold v; unfold BalancedPair at hb; omega) hv hB (by unfold C; omega)
  have hc : BalancedPair (C-1+B/4+v/4) (3*(B/4+v/4+2+v%4/2)) := by
    unfold BalancedPair at *
    unfold v B C
    omega
  exact ⟨_,_,_,by omega,hc,live_join h1 h2⟩

#print axioms bottom_six_triple
#print axioms triple_even_one_return
#print axioms balanced_bottom_six_even_one
end BB6Coverage.Agent47H081
