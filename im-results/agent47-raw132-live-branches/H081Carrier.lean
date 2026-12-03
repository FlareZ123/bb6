import H081PositiveFold
import H081HardTriple

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Two consecutive even sweeps share a common left-word normal form.
The untouched tail is arbitrary, so this is not a finite residue claim. -/
theorem carrier_two_even (s h : Nat) (hs : 0<s) (hh : 0<h)
    (L R : List Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect (1::L) 1 (2*s::2*h::R))
      (sect (0::0::(List.replicate h 1 ++ 0::(List.replicate (s-1) 1 ++ 2::L))) 1 R) := by
  let Q := List.replicate (s-1) 1 ++ 2::L
  have h1 := sect_gap1_even (s-1) 1 L (2*h::R)
  rw [show 2*(s-1)+2=2*s by omega] at h1
  have h2 := sect_gap1_even (h-1) 0 (0::Q) R
  rw [show 2*(h-1)+2=2*h by omega,ones_prefix_one] at h2
  have he : 1::(List.replicate (h-1) 1 ++ 0::Q)=List.replicate h 1 ++ 0::Q := by
    conv => rhs; rw [show h=h-1+1 by omega,List.replicate_succ,List.cons_append]
  rw [he] at h2
  have hj := live_join h1 h2
  refine ⟨_,?_,hj⟩
  omega

/-- A terminal 3 after two even sweeps exposes the leading unary block
at reset, with right runs [4,6]. All previous marked digits survive. -/
theorem carrier_end_three (h : Nat) (hh : 0<h) (Q : List Nat) :
    ∃ t, 0<t ∧ LiveAt t
      (sect (0::0::(List.replicate h 1 ++ 0::Q)) 1 [3])
      (sect (List.replicate (h-1) 1 ++ 0::Q) 3 [4,6]) := by
  let W := List.replicate h 1 ++ 0::Q
  let U := List.replicate (h-1) 1 ++ 0::Q
  have he : W=1::U := by
    unfold W U
    conv => lhs; rw [show h=h-1+1 by omega,List.replicate_succ,List.cons_append]
  have h1 := sect_gap1_odd_end 1 0 (0::W)
  have h1' : LiveAt 10 (sect (0::0::W) 1 [3])
      (sect (1::0::1::1::0::W) 0 []) := by simpa using h1
  have h2 := sect_reset_blank 1 0 (1::1::0::W)
  have h2' := live_adjust (zeq_symm (sect_blank_gap _ 3)) (zeq_refl _) h2
  have h3 := sect_gap1_odd_inner 0 2 1 (1::0::W) []
  have h4 := sect_reset_blank 2 2 (1::0::W)
  have h5 := sect_reset_pos 1 0 2 W [3]
  have h5' : LiveAt 9 (sect (1::0::W) 3 [2,3]) (sect (1::U) 1 [1,5,3]) := by
    rw [← he]; exact h5
  have h6 := sect_gap1_odd_inner 0 4 1 U [3]
  have h7 := sect_reset_pos 4 2 3 U []
  have hj := live_join (live_join (live_join (live_join (live_join (live_join h1' h2') h3) h4) h5') h6) h7
  refine ⟨_,?_,hj⟩
  omega

/-- The analogous terminal 6 exposes the same unary block, now with
right runs [6,6]. This is the carrier of the known 421-step pump. -/
theorem carrier_end_six (h : Nat) (hh : 0<h) (Q : List Nat) :
    ∃ t, 0<t ∧ LiveAt t
      (sect (0::0::(List.replicate h 1 ++ 0::Q)) 1 [6])
      (sect (List.replicate (h-1) 1 ++ 0::Q) 3 [6,6]) := by
  let W := List.replicate h 1 ++ 0::Q
  let U := List.replicate (h-1) 1 ++ 0::Q
  have he : W=1::U := by
    unfold W U
    conv => lhs; rw [show h=h-1+1 by omega,List.replicate_succ,List.cons_append]
  have h1 := sect_gap1_even 2 0 (0::W) []
  have h1' : LiveAt 17 (sect (0::0::W) 1 [6])
      (sect (0::0::1::1::1::0::W) 1 []) := by simpa using h1
  have h2 := sect_reset_blank_zero 0 (1::1::1::0::W)
  have h2' := live_adjust (zeq_symm (sect_blank_gap _ 3)) (zeq_refl _) h2
  have h2'' : LiveAt 8 (sect (0::0::1::1::1::0::W) 1 [])
      (sect (1::1::1::0::W) 2 [3]) :=
    live_adjust (sect_blank_gap _ 1) (zeq_refl _) h2'
  have h3 := sect_gap2 1 3 (1::1::0::W) []
  have h4 := sect_reset_pair_any 4 1 (0::W) []
  have h4' : LiveAt 33 (sect (4::1::1::0::W) 3 [])
      (sect (5::0::W) 3 [3]) := by simpa [boostRuns] using h4
  have h5 := sect_reset_pos 5 0 3 W []
  have h5' : LiveAt 13 (sect (5::0::W) 3 [3]) (sect (1::U) 1 [5,6]) := by
    rw [← he]; exact h5
  have h6 := sect_gap1_odd_inner 2 5 1 U []
  have h7 := sect_reset_pair_any 5 1 (2::U) []
  have h7' : LiveAt 39 (sect (5::1::1::2::U) 3 [])
      (sect (6::2::U) 3 [3]) := by simpa [boostRuns] using h7
  have h8 := sect_reset_pos 6 2 3 U []
  have hj := live_join (live_join (live_join (live_join (live_join (live_join (live_join h1' h2'') h3) h4') h5') h6) h7') h8
  refine ⟨_,?_,hj⟩
  omega

/-- Contract a unary block followed by its separator: odd block length
exposes the suffix, even block length erases the separator. -/
theorem carrier_expose (q r : Nat) (Q : List Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect (List.replicate (2*q+1) 1 ++ 0::Q) 3 [r,6])
      (sect Q 1 [q+1,r+3*(q+1),6]) := by
  have h1 := sect_reset_pairs 1 q r (0::Q) [6]
  have h2 := sect_reset_pos (1+q) 0 (r+3*q) Q [6]
  have hj := live_join h1 h2
  rw [← List.cons_append,← List.replicate_succ,show 1+q=q+1 by omega,show r+3*q+3=r+3*(q+1) by omega] at hj
  refine ⟨_,?_,hj⟩
  omega

theorem carrier_erase (q r : Nat) (Q : List Nat) :
    ∃ t, 0<t ∧ LiveAt t (sect (List.replicate (2*q+2) 1 ++ 0::Q) 3 [r,6])
      (sect ((q+1)::Q) 3 [r+3*(q+1),6]) := by
  have h1 := sect_reset_pairs 1 q r (1::0::Q) [6]
  have h2 := sect_reset_pair (1+q) 0 (r+3*q) Q [6]
  have hj := live_join h1 h2
  rw [Nat.add_zero,show 1+q=q+1 by omega,show r+3*q+3=r+3*(q+1) by omega] at hj
  have he : 1::(List.replicate (2*q) 1 ++ 1::0::Q)=List.replicate (2*q+2) 1 ++ 0::Q := by
    rw [List.replicate_succ',List.append_assoc,List.singleton_append,List.replicate_succ,List.cons_append]
  rw [he] at hj
  refine ⟨_,?_,hj⟩
  omega

#print axioms carrier_two_even
#print axioms carrier_end_three
#print axioms carrier_end_six
#print axioms carrier_expose
#print axioms carrier_erase
end BB6Coverage.Agent47H081
