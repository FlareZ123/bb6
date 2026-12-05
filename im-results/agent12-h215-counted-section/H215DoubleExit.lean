import H215FrameDischarge
namespace H215

def DoubleActive (s : DoubleParams) : Prop :=
  7≤s.k ∧ s.k%2=1 ∧ s.j%3=2 ∧ 1≤s.b ∧ s.rho≤1

def doubleOuterMass (s : DoubleParams) : Nat := 2*s.k+s.j+3*s.rho

theorem double_even_outer_mass {s t : DoubleParams} (h : DoubleEvenLink s t) :
    doubleOuterMass t=doubleOuterMass s+3+s.rho := by
  obtain ⟨d,q,a,hd,hr,hr',hk,hj,ha,hk',hj',hb⟩ := h
  unfold doubleOuterMass
  omega

theorem double_even_balanced {s t : DoubleParams} (h : DoubleEvenLink s t) :
    t.j≤t.k ∧ t.rho≤1 := by
  obtain ⟨d,q,a,hd,hr,hr',hk,hj,ha,hk',hj',hb⟩ := h
  omega

theorem double_chain_outer_mass {n : Nat} {s t : DoubleParams}
    (h : DoubleEvenChain n s t) :
    doubleOuterMass s+3*n≤doubleOuterMass t := by
  induction h with
  | nil s => omega
  | cons h₁ h₂ ih =>
    have hh := double_even_outer_mass h₁
    omega

theorem double_chain_balanced {n : Nat} {s t : DoubleParams}
    (h : DoubleEvenChain n s t) (hj : s.j≤s.k) (hr : s.rho≤1) :
    t.j≤t.k ∧ t.rho≤1 := by
  induction h with
  | nil s => exact ⟨hj,hr⟩
  | cons h₁ h₂ ih =>
    obtain ⟨hj',hr'⟩ := double_even_balanced h₁
    exact ih hj' hr'

/-- The arithmetic branch cannot iterate forever. This statement gives a
    finite chain to an actual failing guard, rather than a bound on a
    hypothetically chosen finite chain. -/
theorem double_active_exit (s : DoubleParams) :
    ∃ n t, DoubleEvenChain n s t ∧ ¬ DoubleActive t := by
  have aux (m : Nat) : ∀ s : DoubleParams, (doubleImbalance s).natAbs=m →
      ∃ n t, DoubleEvenChain n s t ∧ ¬ DoubleActive t := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro s hs
      by_cases ha : DoubleActive s
      · obtain ⟨hk,ho,hj,hb,hr⟩ := ha
        obtain ⟨t,ht⟩ := double_even_link_exists s hk ho hj hb hr
        have hc := double_even_contract ht
        have hn := Int.natAbs_pos.mpr (double_even_nonzero ht)
        have hlt : (doubleImbalance t).natAbs<m := by omega
        obtain ⟨n,u,hu,hnot⟩ := ih _ hlt t rfl
        exact ⟨n+1,u,.cons ht hu,hnot⟩
      · exact ⟨0,s,.nil s,ha⟩
  exact aux _ s rfl

/-- Balanced, large-outer-mass sections with enough inner pairs exit the
    repeated shrinking branch before either alternating block is small.
    The exit is forced by the parity or unary-residue condition alone. -/
theorem double_active_exit_safe (s : DoubleParams) (L : Nat)
    (hj : s.j≤s.k) (hr : s.rho≤1) (hm : 24≤doubleOuterMass s)
    (hD : (doubleImbalance s).natAbs<2^L) (hb : L+7≤s.b) :
    ∃ n t, n≤L ∧ DoubleEvenChain n s t ∧ 7≤t.k ∧ 7≤t.b ∧
      t.j≤t.k ∧ t.rho≤1 ∧ (t.k%2≠1 ∨ t.j%3≠2) := by
  obtain ⟨n,t,h,he⟩ := double_active_exit s
  obtain ⟨hn,hb'⟩ := double_chain_preserves_inner h hD hb
  obtain ⟨hj',hr'⟩ := double_chain_balanced h hj hr
  have hmass := double_chain_outer_mass h
  have hk : 7≤t.k := by unfold doubleOuterMass at hmass hm; omega
  have hout : t.k%2≠1 ∨ t.j%3≠2 := by
    unfold DoubleActive at he
    omega
  exact ⟨n,t,hn,h,hk,hb',hj',hr',hout⟩

theorem double_active_exit_run (s : DoubleParams) (L u tag : Nat)
    (hj : s.j≤s.k) (hr : s.rho≤1) (hm : 24≤doubleOuterMass s)
    (hD : (doubleImbalance s).natAbs<2^L) (hb : L+7≤s.b) :
    ∃ steps t, run steps (doubleSection s.k s.j s.b u s.rho tag)=
      some (doubleSection t.k t.j t.b u t.rho tag) ∧
      7≤t.k ∧ 7≤t.b ∧ t.j≤t.k ∧ t.rho≤1 ∧
      (t.k%2≠1 ∨ t.j%3≠2) ∧ doubleOuterMass s≤doubleOuterMass t := by
  obtain ⟨n,t,hn,h,hk,hb',hj',hr',hout⟩ := double_active_exit_safe s L hj hr hm hD hb
  obtain ⟨steps,hs,hrun⟩ := double_even_chain_run h u tag
  have hm' := double_chain_outer_mass h
  exact ⟨steps,t,hrun,hk,hb',hj',hr',hout,by omega⟩

#print axioms double_active_exit
#print axioms double_active_exit_safe
#print axioms double_active_exit_run
end H215
