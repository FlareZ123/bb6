import H081HardSeven
import H081CarrierHistory
import H081FrontCompress

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- The previously unresolved middle-carrier odd-one exit has an exact
four-run image, valid for arbitrary input sizes. -/
theorem bottom_twenty_three_image (h r : Nat) (hh : 0<h) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [2*h+2,64*r+23])
      (sect [] 1 [(h+1)/2,4*r+1+3*(h/2+1),51*r+22,9*r+12]) := by
  let q := 4*r+1
  let F := List.replicate (2*q-1) false ++ true::List.replicate h false
  obtain ⟨t,ht,h1⟩ := bottom_seven_carrier h q (by omega)
  have h1' : LiveAt t (sect [] 1 [2*h+2,64*r+23])
      (carrierState (12*r+5) .middle F) := by
    simpa only [F,q,show 16*(4*r+1)+7=64*r+23 by omega,
      show 3*(4*r+1)+2=12*r+5 by omega] using h1
  have h2 := sect_odd_burst_one (3*r+1) (36*r+18) (F.map flagDigit) [6] (by omega)
  have h2' : LiveAt ((12*(3*r+1)+6+5*(36*r+18))+pairCost (36*r+18) (3*r+1)+(10+(36*r+18)+(3*r+1))) (carrierState (12*r+5) .middle F)
      (sect (List.replicate (2*q-1) 1 ++ 2::List.replicate h 1) 3 [39*r+19,9*r+12]) := by
    simpa only [carrierState,CarrierKind.d,CarrierKind.e,F,List.map_append,
      List.map_cons,flags_unary,flagDigit,ite_true,boostRuns,
      show 4*(3*r+1)+1=12*r+5 by omega,
      show 3*(12*r+5)+4=36*r+18+1 by omega,
      show 36*r+18+(3*r+1)=39*r+19 by omega,
      show 6+3*(3*r+1+1)=9*r+12 by omega] using h2
  obtain ⟨u,hu,h3⟩ := history_block_emit q (by omega) (List.replicate h 1) [39*r+19,9*r+12]
  have h3' : LiveAt u
      (sect (List.replicate (2*q-1) 1 ++ 2::List.replicate h 1) 3 [39*r+19,9*r+12])
      (sect (List.replicate h 1) 3 [q,51*r+22,9*r+12]) := by
    simpa only [boostRuns,q,show 39*r+19+3*(4*r+1)=51*r+22 by omega] using h3
  obtain ⟨v,hv,h4⟩ := history_unary_finish h hh [q,51*r+22,9*r+12]
  have h4' : LiveAt v (sect (List.replicate h 1) 3 [q,51*r+22,9*r+12])
      (sect [] 1 [(h+1)/2,4*r+1+3*(h/2+1),51*r+22,9*r+12]) := by
    simpa only [boostRuns,q] using h4
  exact ⟨_,by omega,live_join (live_join (live_join h1' h2') h3') h4'⟩

/-- Four-run even-one compression; the existing third-run transfer
does not require the fourth run to be empty. -/
theorem front_even_one_four (a b c d : Nat) (ha : 0<a) (he : a%2=0)
    (hb : b%4=1) (hc : 1<c) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 [a,b,c,d])
      (sect [] 1 [c-1+b/4+a/4,d+3*(b/4+a/4+2+a%4/2)]) := by
  let h := a/2-1
  let q := b/4
  let w := c-1
  have ha' : 2*h+2=a := by omega
  have hb' : 4*q+1=b := by omega
  have hc' : w+1=c := by omega
  obtain ⟨t,ht,h1⟩ := front_even_one_prefix h q w (by omega) [d]
  rw [ha',hb',hc'] at h1
  by_cases hm : a%4=0
  · have hh : h+1=2*(a/4) := by omega
    rw [hh] at h1
    have h2 := finish_even (w+q) (a/4) (boostRuns (q+1) [d]) (by omega)
    have h2' : LiveAt (pairCost (w+q) (a/4)+(8+(w+q)+a/4)) (sect ((w+q)::List.replicate (2*(a/4)) 1) 3 (boostRuns (q+1) [d]))
        (sect [] 1 [c-1+b/4+a/4,d+3*(b/4+a/4+2+a%4/2)]) := by
      simpa only [boostRuns,w,q,hm,Nat.zero_div,Nat.add_zero,
        show d+3*(b/4+1)+3*(a/4+1)=d+3*(b/4+a/4+2) by omega] using h2
    exact ⟨_,by omega,live_join h1 h2'⟩
  · have hh : h+1=2*(a/4)+1 := by omega
    rw [hh] at h1
    have h2 := finish_odd (w+q) (a/4) (boostRuns (q+1) [d]) (by omega)
    have h2' : LiveAt (pairCost (w+q) (a/4)+(9+6*(w+q+a/4))+(8+(w+q)+a/4)) (sect ((w+q)::List.replicate (2*(a/4)+1) 1) 3 (boostRuns (q+1) [d]))
        (sect [] 1 [c-1+b/4+a/4,d+3*(b/4+a/4+2+a%4/2)]) := by
      simpa only [boostRuns,w,q,show a%4/2=1 by omega,
        show d+3*(b/4+1)+3*(a/4+2)=d+3*(b/4+a/4+2+1) by omega] using h2
    exact ⟨_,by omega,live_join h1 h2'⟩

/-- A new infinite rectangle of balanced input pairs returns to the
balanced cone. This is not a finite residue search. -/
theorem balanced_bottom_twenty_three (n m : Nat) (hb : BalancedPair n m)
    (hn : n%16=0) (hm : m%64=23) : Affine.PairReturn n m := by
  let h := n/2-1
  let r := m/64
  let v := n/4
  have hn' : 2*h+2=n := by unfold BalancedPair at hb; omega
  have hh : 0<h := by unfold BalancedPair at hb; omega
  have hm' : 64*r+23=m := by omega
  obtain ⟨t,ht,h1⟩ := bottom_twenty_three_image h r hh
  rw [hn',hm',show (h+1)/2=v by omega,show h/2+1=v by omega] at h1
  obtain ⟨u,hu,h2⟩ := front_even_one_four v (4*r+1+3*v) (51*r+22) (9*r+12)
    (by unfold BalancedPair at hb; omega) (by omega) (by omega) (by omega)
  have hb' : BalancedPair (51*r+22-1+(4*r+1+3*v)/4+v/4)
      (9*r+12+3*((4*r+1+3*v)/4+v/4+2+v%4/2)) := by
    unfold BalancedPair at *
    omega
  exact ⟨_,_,_,by omega,hb',live_join h1 h2⟩

#print axioms bottom_twenty_three_image
#print axioms front_even_one_four
#print axioms balanced_bottom_twenty_three
end BB6Coverage.Agent47H081
