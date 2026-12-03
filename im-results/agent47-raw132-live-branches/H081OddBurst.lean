import H081Section

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- Boost the current right head by 3q; on blank right create it if q>0. -/
def boostRuns (q : Nat) (R : List Nat) : List Nat :=
  match R with
  | [] => if q=0 then [] else [3*q]
  | n::R => (n+3*q)::R

theorem boostRuns_zero (R : List Nat) : boostRuns 0 R = R := by
  cases R <;> simp [boostRuns]

theorem boostRuns_succ (q : Nat) (R : List Nat) :
    boostRuns 1 (boostRuns q R) = boostRuns (q+1) R := by
  cases R with
  | nil =>
    cases q with
    | zero => rfl
    | succ q => simp [boostRuns]; omega
  | cons n R => simp [boostRuns]; omega

theorem sect_reset_pair_any (a c : Nat) (L R : List Nat) :
    LiveAt (9+6*a) (sect (a::1::c::L) 3 R)
      (sect ((a+c)::L) 3 (boostRuns 1 R)) := by
  cases R with
  | nil =>
    have h := live_join (sect_reset_blank a 1 (c::L)) (sect_gap2 c a L [3])
    rw [show 8+a+1+5*a=9+6*a by omega, Nat.add_comm c a] at h
    exact h
  | cons n R =>
    simpa only [boostRuns, Nat.mul_one] using sect_reset_pair a c n L R

/-- The paired-reset contraction works uniformly on blank and nonblank
right stacks, including the first pair that creates a right run. -/
theorem sect_reset_pairs_any (a k : Nat) (L R : List Nat) :
    LiveAt (pairCost a k) (sect (a::(List.replicate (2*k) 1 ++ L)) 3 R)
      (sect ((a+k)::L) 3 (boostRuns k R)) := by
  cases R with
  | cons n R => exact sect_reset_pairs a k n L R
  | nil =>
    cases k with
    | zero =>
      simp only [pairCost,Nat.mul_zero,List.replicate_zero,List.nil_append,Nat.add_zero,boostRuns,ite_true]
      exact live_exact rfl
    | succ k =>
      rw [show 2*(k+1)=2*k+1+1 by omega, List.replicate_succ,List.replicate_succ]
      simp only [List.cons_append]
      have h := live_join (sect_reset_pair_any a 1 (List.replicate (2*k) 1 ++ L) [])
        (sect_reset_pairs (a+1) k 3 L [])
      rw [show a+1+k=a+(k+1) by omega,show 3+3*k=3*(k+1) by omega] at h
      simpa only [pairCost,boostRuns,Nat.succ_ne_zero,ite_false] using h

/-- Odd phase-one sweep with a leading 1 and n=1 mod 4. Every newly
inserted digit is removed before the next phase-one sweep, irrespective
of the untouched suffix L. The new 2 is the second digit of the final
reset, not a persistent interior mark. -/
theorem sect_odd_burst_one (q m : Nat) (L R : List Nat) (hm : 0<m) :
    LiveAt ((12*q+6+5*m)+pairCost m q+(10+m+q))
      (sect (1::L) 1 ((4*q+1)::(m+1)::R))
      (sect L 3 ((m+q)::boostRuns (q+1) R)) := by
  have h1 := sect_gap1_odd_inner (2*q) m 1 L R
  have h2 := sect_reset_pairs_any m q (2::L) R
  have h3 := reset_out_live (m+q) 2 L (boostRuns q R)
  have he : m+q≠0 := by omega
  have hs : (resetOut (m+q) 2 L (boostRuns q R)).encode =
      sect L 3 ((m+q)::boostRuns (q+1) R) := by
    rw [← boostRuns_succ]
    cases hh : boostRuns q R <;> simp only [resetOut,he,ite_false,Section.encode,boostRuns,Nat.mul_one,Nat.reduceAdd,Nat.one_ne_zero]
  rw [hs] at h3
  have h := live_join (live_join h1 h2) h3
  rw [show 2*(2*q)+1=4*q+1 by omega,
      show 6*(2*q)+6+5*m=12*q+6+5*m by omega,
      show 8+(m+q)+2=10+m+q by omega] at h
  exact h

/-- Odd phase-one sweep with n=3 mod 4. The inserted 2 is absorbed
into the leading reset digit by one final pair. No new interior mark
survives this entire exact burst. -/
theorem sect_odd_burst_three (q m : Nat) (L R : List Nat) :
    LiveAt ((12*q+12+5*m)+pairCost m q+(9+6*(m+q)))
      (sect (1::L) 1 ((4*q+3)::(m+1)::R))
      (sect ((m+q+2)::L) 3 (boostRuns (q+1) R)) := by
  have h1 := sect_gap1_odd_inner (2*q+1) m 1 L R
  rw [show 2*q+1=2*q+1 by rfl, List.replicate_succ']
    at h1
  simp only [List.append_assoc,List.singleton_append] at h1
  have h2 := sect_reset_pairs_any m q (1::2::L) R
  have h3 := sect_reset_pair_any (m+q) 2 L (boostRuns q R)
  have h := live_join (live_join h1 h2) h3
  rw [boostRuns_succ,show 2*(2*q+1)+1=4*q+3 by omega,
      show 6*(2*q+1)+6+5*m=12*q+12+5*m by omega] at h
  exact h

#print axioms sect_reset_pairs_any
#print axioms sect_odd_burst_one
#print axioms sect_odd_burst_three
end BB6Coverage.Agent47H081
