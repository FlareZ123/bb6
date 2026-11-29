import FailureBudgetRepunit
import DrainImageAP
import DrainImageSource

namespace BB6.Agent27FailureBudgetDecoder
open BB6.Agent41DrainImageDecoder
open BB6.Agent41DrainImageSource
open BB6.Agent49InverseWindowSource
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

theorem repunit_eq_tau (k : Nat) : repunit k=tau k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repunit,tau,ih]

theorem tau_two (k : Nat) : tau (k+2)=9*tau k+4 := by
  rw [show k+2=k+1+1 by omega,tau,tau]
  omega

/-- Agent41's source-certified double-image gap selects one member
    of each of the disjoint triples used by our near-repunit theorem. -/
theorem actual_choose (m t : Nat) (hm : 5≤m) (ht : t≤m) :
    ∃ r, r≤2 ∧ blocked (bandRow m t r) := by
  let k := 12*m+5
  let j := 9*t+2
  have hk : 2≤k := by dsimp [k]; omega
  have hj : 1≤j := by dsimp [j]; omega
  have hbnd : j+6≤k+5 := by dsimp [k,j]; omega
  have hp : k%2≠0 := by dsimp [k]; omega
  have hb := blocked_band_six excessLaws k j hk hj hbnd
  dsimp at hb
  simp only [if_neg hp,Nat.add_zero] at hb
  have hrep : repunit (12*m+7)=9*tau k+4 := by
    rw [repunit_eq_tau,show 12*m+7=k+2 by dsimp [k] <;> omega,tau_two]
  have h0 : bandRow m t 0=9*tau k+2*j := by unfold bandRow; rw [hrep]; dsimp [j]; omega
  have h1 : bandRow m t 1=9*tau k+2*j+6 := by unfold bandRow; rw [hrep]; dsimp [j]; omega
  have h2 : bandRow m t 2=9*tau k+2*j+12 := by unfold bandRow; rw [hrep]; dsimp [j]; omega
  rcases hb with h|h|h
  · exact ⟨0,by decide,h0.symm ▸ h⟩
  · exact ⟨1,by decide,h1.symm ▸ h⟩
  · exact ⟨2,by decide,h2.symm ▸ h⟩

/-- Whole odd minimum row, not just the fixed-gap example, has no
    predecessor whenever the source-certified image gate is blocked. -/
theorem blocked_odd_min_no_parent (q : Nat) (hq : 14<q) (hp : q%2=1)
    (hb : blocked q) (a d x y : Nat) (hx : x%2=0) (hmin : min x y=q) :
    highLevelNext (.D a d)≠some (.D x y) := by
  obtain ⟨he,hle⟩ := odd_min_eq_second x y q hx hp hmin
  subst y
  apply no_parent_of_blocked a d x q hq _ hb
  exact Nat.le_trans (large_row_budget q hq) hle

/-- The entire even-first part of an odd minimum row is excluded from
    every genuine blank-tape orbit index. -/
theorem blocked_odd_min_root (q : Nat) (hq : 14<q) (hp : q%2=1)
    (hb : blocked q) : ∀ n a d, a%2=0 → min a d=q →
      BB6.Agent49ParitySource.run n≠some (.D a d) := by
  exact excluded_odd_minimum blocked BB6.Agent49ParitySource.run
    root_excluded_of_blocked q hq hp hb

/-- For each m≥5 there are m+1 disjoint triples, each with one selected
    minimum row that is wholly root-inaccessible and contains at least
    4m+1 distinct immediate halters. The injection is band_pairs_injective. -/
theorem actual_excluded_terminal_band (m t : Nat) (hm : 5≤m) (ht : t≤m) :
    ∃ r, r≤2 ∧ blocked (bandRow m t r) ∧
      (∀ n a d, a%2=0 → min a d=bandRow m t r →
        BB6.Agent49ParitySource.run n≠some (.D a d)) ∧
      (∀ s, s≤4*m →
        let q := bandRow m t r
        let a := q+5+2*m+2*s
        a%2=0 ∧ min a q=q ∧ highLevelNext (.D a q)=none) := by
  exact dense_excluded_terminal_band blocked BB6.Agent49ParitySource.run
    actual_choose root_excluded_of_blocked m t hm ht

#print axioms actual_choose
#print axioms blocked_odd_min_no_parent
#print axioms blocked_odd_min_root
#print axioms actual_excluded_terminal_band
end BB6.Agent27FailureBudgetDecoder
