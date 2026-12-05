import H081CarrierDescent
import H081HardSixEven

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- An odd leading run followed by two positive runs compresses an
arbitrary blank-left right stack, not only a triple. -/
theorem front_odd_compress (n b c : Nat) (R : List Nat) (ho : n%2=1)
    (hb : 1<b) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 (n::b::c::R))
      (sect [] 1 ((b-1+n/4+(if n%4=3 then 1 else 0))::(c+3*(n/4+2))::R)) := by
  let q := n/4
  let m := b-1
  have hm : 0<m := by omega
  have he : b=m+1 := by omega
  by_cases hn : n%4=1
  · have hq : n=4*q+1 := by omega
    have h1 := sect_gap1_odd_inner (2*q) m 0 [] (c::R)
    rw [show 2*(2*q)+1=4*q+1 by omega,← List.replicate_succ'] at h1
    have h1' := live_adjust (zeq_symm (sect_pad_left [] ((4*q+1)::(m+1)::c::R) 1 1)) (zeq_refl _) h1
    have h := live_join h1' (finish_odd m q (c::R) hm)
    have h' : LiveAt (6*(2*q)+6+5*m+(pairCost m q+(9+6*(m+q))+(8+m+q)))
        (sect [] 1 (n::b::c::R))
        (sect [] 1 ((b-1+n/4+(if n%4=3 then 1 else 0))::(c+3*(n/4+2))::R)) := by
      rw [if_neg (by omega : ¬n%4=3),Nat.add_zero]
      simpa only [boostRuns,← he,← hq,q,m,Nat.add_zero] using h
    exact ⟨_,by omega,h'⟩
  · have hq : n=4*q+3 := by omega
    have h1 := sect_gap1_odd_inner (2*q+1) m 0 [] (c::R)
    rw [show 2*(2*q+1)+1=4*q+3 by omega,← List.replicate_succ',
        show 2*q+1+1=2*(q+1) by omega] at h1
    have h1' := live_adjust (zeq_symm (sect_pad_left [] ((4*q+3)::(m+1)::c::R) 1 1)) (zeq_refl _) h1
    have h := live_join h1' (finish_even m (q+1) (c::R) hm)
    have h' : LiveAt (6*(2*q+1)+6+5*m+(pairCost m (q+1)+(8+m+(q+1))))
        (sect [] 1 (n::b::c::R))
        (sect [] 1 ((b-1+n/4+(if n%4=3 then 1 else 0))::(c+3*(n/4+2))::R)) := by
      simpa only [boostRuns,← he,← hq,show q+1+1=q+2 by omega,Nat.add_assoc,q,m,show n%4=3 by omega,ite_true] using h
    exact ⟨_,by omega,h'⟩

/-- The even-first, middle-one-mod-four prefix erases its intervening
separator with any untouched right suffix. -/
theorem front_even_one_prefix (h q c : Nat) (hc : 0<c) (R : List Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 ((2*h+2)::(4*q+1)::(c+1)::R))
      (sect ((c+q)::List.replicate (h+1) 1) 3 (boostRuns (q+1) R)) := by
  let W := List.replicate (h+1) 1
  have h1 := sect_gap1_even h 0 [] ((4*q+1)::(c+1)::R)
  rw [← List.replicate_succ'] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] ((2*h+2)::(4*q+1)::(c+1)::R) 1 1)) (zeq_refl _) h1
  have h2 := sect_gap1_odd_inner (2*q) c 0 (0::W) R
  rw [show 2*(2*q)+1=4*q+1 by omega] at h2
  have h3 := sect_reset_pairs_any c q (1::0::W) R
  have h4 := sect_reset_pair_any (c+q) 0 W (boostRuns q R)
  rw [Nat.add_zero,boostRuns_succ] at h4
  have hj := live_join (live_join (live_join h1' h2) h3) h4
  refine ⟨_,?_,hj⟩
  omega

/-- Even-first and middle 3 modulo 4 exposes the preserved unary word
and consumes a full right run. This formula applies at arbitrary depth. -/
theorem front_even_three_prefix (h q c : Nat) (hc : 0<c) (R : List Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect [] 1 ((2*h+2)::(4*q+3)::(c+1)::R))
      (sect (List.replicate (h+1) 1) 1 ((c+q+1)::boostRuns (q+2) R)) := by
  let W := List.replicate (h+1) 1
  have h1 := sect_gap1_even h 0 [] ((4*q+3)::(c+1)::R)
  rw [← List.replicate_succ'] at h1
  have h1' := live_adjust (zeq_symm (sect_pad_left [] ((2*h+2)::(4*q+3)::(c+1)::R) 1 1)) (zeq_refl _) h1
  have h2 := sect_gap1_odd_inner (2*q+1) c 0 (0::W) R
  rw [show 2*(2*q+1)+1=4*q+3 by omega] at h2
  have hw : List.replicate (2*q+1) 1 ++ (0+1)::0::W = List.replicate (2*(q+1)) 1 ++ 0::W := by
    simp only [Nat.zero_add]
    conv => rhs; rw [show 2*(q+1)=2*q+1+1 by omega,List.replicate_succ',List.append_assoc,List.singleton_append]
  rw [hw] at h2
  have h3 := sect_reset_pairs_any c (q+1) (0::W) R
  have h4 := reset_out_live (c+(q+1)) 0 W (boostRuns (q+1) R)
  have he : (resetOut (c+(q+1)) 0 W (boostRuns (q+1) R)).encode =
      sect W 1 ((c+q+1)::boostRuns (q+2) R) := by
    have hh : c+(q+1)≠0 := by omega
    have h' : (resetOut (c+(q+1)) 0 W (boostRuns (q+1) R)).encode =
        sect W 1 ((c+(q+1))::boostRuns 1 (boostRuns (q+1) R)) := by
      generalize hV : boostRuns (q+1) R=V
      cases V <;> simp only [resetOut,hh,ite_false,Section.encode,boostRuns,
        Nat.mul_one,Nat.reduceAdd,Nat.one_ne_zero,Nat.zero_add]
    rw [boostRuns_succ,show q+1+1=q+2 by omega] at h'
    simpa only [Nat.add_assoc] using h'
  rw [he] at h4
  have hj := live_join (live_join (live_join h1' h2) h3) h4
  refine ⟨_,?_,hj⟩
  omega

#print axioms front_odd_compress
#print axioms front_even_one_prefix
#print axioms front_even_three_prefix
end BB6Coverage.Agent47H081
