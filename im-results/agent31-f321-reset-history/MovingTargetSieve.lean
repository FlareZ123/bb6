import MovingTargetPeriodic

/-! Adaptive residue certificate for all Far-to-one producers in a finite
parameter interval. Rejected classes use the universal periodicity theorem,
not repeated giant-counter simulations. -/

namespace BB6.Agent31F321MovingTarget
open BB6.Agent31F321Density
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

def farTest (n k : Nat) : Bool :=
  accept n (42*k+44) (126*k+146)

def sieve (B fuel n r : Nat) : Bool :=
  if r>B then true
  else if farTest n r=false then true
  else if r+2^(n+1)>B then !farTest (min 52 (24*r+18)) r
  else match fuel with
    | 0 => false
    | f+1 => sieve B f (n+1) r &&
             sieve B f (n+1) (r+2^(n+1))
termination_by fuel

private theorem far_shift (n r j : Nat) :
    farTest n (r+2^(n+1)*j)=farTest n r := by
  have h := producer_shift n r 0 j 0
  simpa only [Nat.mul_zero,Nat.add_zero,farTest] using h

private theorem pow_step (n : Nat) : 2^(n+1+1)=2*2^(n+1) := by
  rw [Nat.pow_succ,Nat.mul_comm]

/-- A successful class sieve certifies a rejected test at a depth no greater
than the root-safe barrier for each represented k>=2. -/
theorem sieve_sound (B fuel n r k : Nat)
    (hB : k≤B) (hk : 2≤k) (hn : n+fuel≤52)
    (hclass : ∃ j, k=r+2^(n+1)*j)
    (hc : sieve B fuel n r=true) :
    ∃ L, L≤24*k+18 ∧ farTest L k=false := by
  obtain ⟨j,hj⟩ := hclass
  rw [sieve] at hc
  split at hc
  · omega
  · split at hc
    · rename_i htest
      refine ⟨n,by omega,?_⟩
      rw [hj,far_shift]
      exact htest
    · split at hc
      · rename_i hsingle
        have hz : j=0 := by
          by_contra hh
          have he : j=j-1+1 := by omega
          have hm : 2^(n+1)*j=2^(n+1)*(j-1)+2^(n+1) := by
            conv_lhs => rw [he,Nat.mul_add,Nat.mul_one]
          omega
        have hkr : k=r := by simp only [hz,Nat.mul_zero,Nat.add_zero] at hj; exact hj
        subst k
        refine ⟨min 52 (24*r+18),Nat.min_le_right _ _,?_⟩
        exact Bool.not_eq_true.mp hc
      · cases fuel with
        | zero => simp at hc
        | succ f =>
          have hboth := Bool.and_eq_true.mp hc
          have hp := pow_step n
          by_cases he : j%2=0
          · have hpar : j=2*(j/2) := by omega
            have hmul : 2^(n+1)*j=2^(n+1+1)*(j/2) := by
              rw [hp]
              calc
                2^(n+1)*j=2^(n+1)*(2*(j/2)) := congrArg (fun z=>2^(n+1)*z) hpar
                _ = 2*2^(n+1)*(j/2) := by ac_rfl
            apply sieve_sound B f (n+1) r k hB hk (by omega) _ hboth.1
            exact ⟨j/2,by rw [hj,hmul]⟩
          · have hpar : j=2*(j/2)+1 := by omega
            have hmul : 2^(n+1)*j=2^(n+1+1)*(j/2)+2^(n+1) := by
              rw [hp]
              calc
                2^(n+1)*j=2^(n+1)*(2*(j/2)+1) := congrArg (fun z=>2^(n+1)*z) hpar
                _ = 2*2^(n+1)*(j/2)+2^(n+1) := by
                    rw [Nat.mul_add,Nat.mul_one,
                      show 2^(n+1)*(2*(j/2))=2*2^(n+1)*(j/2) by ac_rfl]
            apply sieve_sound B f (n+1) (r+2^(n+1)) k hB hk (by omega) _ hboth.2
            exact ⟨j/2,by rw [hj,hmul]; omega⟩
termination_by fuel
decreasing_by all_goals omega

/-- Uniform finite-interval source exclusion from the two initial classes. -/
theorem sieve_root_exclusion {B fuel k A t : Nat}
    (hf : fuel≤52) (hB : k≤B) (hk : 2≤k)
    (h0 : sieve B fuel 0 0=true) (h1 : sieve B fuel 0 1=true)
    (hA : 7*A+42*k+58=2^(24*k+25)) :
    ¬CounterReach 1 1 t A (3*A+1) := by
  intro hr
  have hclasses : ∃ L, L≤24*k+18 ∧ farTest L k=false := by
    by_cases he : k%2=0
    · exact sieve_sound B fuel 0 0 k hB hk (by omega)
        ⟨k/2,by omega⟩ h0
    · exact sieve_sound B fuel 0 1 k hB hk (by omega)
        ⟨k/2,by omega⟩ h1
  obtain ⟨L,hL,hno⟩ := hclasses
  have hy := dangerous_accept_at (s:=0) hA (by omega) (by omega) hr hL
  simp only [Nat.mul_zero,Nat.add_zero] at hy
  exact Bool.noConfusion (hno.symm.trans hy)

/-- Small independent cases and the compressed 0..100000 certificate.
All checks are kernel evaluation of the exact Boolean test. -/
set_option maxHeartbeats 0 in
theorem sieve_100000_even : sieve 100000 17 0 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem sieve_100000_odd : sieve 100000 17 0 1=true := by decide +kernel

theorem farOne_100000_excluded {k A t : Nat}
    (hk : k≤100000) (hA : 7*A+42*k+58=2^(24*k+25)) :
    ¬CounterReach 1 1 t A (3*A+1) := by
  by_cases hh : 2≤k
  · exact sieve_root_exclusion (B:=100000) (fuel:=17)
      (by decide) hk hh sieve_100000_even sieve_100000_odd hA
  · have hs : k=0∨k=1 := by omega
    rcases hs with rfl|rfl
    · exact farOne_excluded_of_test hA (by decide +kernel)
    · exact farOne_excluded_of_test hA (by decide +kernel)

#print axioms sieve_sound
#print axioms sieve_root_exclusion
#print axioms farOne_100000_excluded
end BB6.Agent31F321MovingTarget
