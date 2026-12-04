import PairedGapSweep
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

def resetCfg (v : Variant) (gs : List Nat) : Cfg :=
  match v with
  | .RA => rc A [true] ([true] ++ revCodes gs ++ finish)
  | .RD => rc D [true] ([true] ++ revCodes gs ++ finish)
  | .LB => rc B [] ([false,true,true] ++ revCodes gs ++ finish)

/-- Exact transfer into the only variant-specific phase. -/
theorem launch_reset (v : Variant) (gs : List Nat) :
    run v (3 + leftCost gs + 2) (sectionCfg gs 0) = some (resetCfg v gs) := by
  have h1 : run v 3 (sectionCfg gs 0) = some (lc D (gaps gs) finish) := by
    simp only [sectionCfg, xs, List.append_nil]
    rfl
  have h2 := left_gaps v gs [] finish
  rw [List.append_nil] at h2
  have h3 : run v 2 (lc D [] (revCodes gs ++ finish)) =
      some (resetCfg v gs) := by cases v <;> rfl
  exact chain v (chain v h1 h2) h3

/-- Prefix reachability: existence of a longer defined run gives a shorter one. -/
theorem prefix_defined (v : Variant) (n m : Nat) (c d : Cfg)
    (h : run v (n+m) c = some d) : ∃ c', run v n c = some c' := by
  change iter (step v) (n+m) c = some d at h
  rw [iter_add] at h
  change (run v n c).bind (run v m) = some d at h
  cases h' : run v n c with
  | none => simp [h'] at h
  | some c' => exact ⟨c',rfl⟩

/-- Sufficiency of the reset-only obligation. No other unbounded machine
    behavior needs to be analyzed to prove nonhalting for these six seeds. -/
def ResetClosed (v : Variant) : Prop :=
  ∀ gs : List Nat, gs ≠ [] → ∃ t gs' k, run v t (resetCfg v gs) =
    some (sectionCfg gs' (k+1))

theorem return_epoch (v : Variant) (h : ResetClosed v) (gs : List Nat) (k : Nat) :
    ∃ t gs' k', 1 ≤ t ∧ run v t (sectionCfg gs (k+1)) =
      some (sectionCfg gs' (k'+1)) := by
  let ws := List.replicate (k+1) 1 ++ gs
  have hn : ws ≠ [] := by simp [ws]
  obtain ⟨t,gs',k',ht⟩ := h ws hn
  have h1 := regular_epoch v gs (k+1)
  have h2 := launch_reset v ws
  have h3 := chain v (chain v h1 h2) ht
  exact ⟨epochCost gs (k+1) + (3+leftCost ws+2)+t,gs',k',by omega,h3⟩

theorem section_defined (v : Variant) (h : ResetClosed v) (n : Nat) :
    ∀ gs k, ∃ t gs' k', n ≤ t ∧
      run v t (sectionCfg gs (k+1)) = some (sectionCfg gs' (k'+1)) := by
  induction n with
  | zero => intro gs k; exact ⟨0,gs,k,by omega,rfl⟩
  | succ n ih =>
    intro gs k
    obtain ⟨t,a,b,ht,hr⟩ := return_epoch v h gs k
    obtain ⟨u,gs',k',hu,hs⟩ := ih a b
    exact ⟨t+u,gs',k',by omega,chain v hr hs⟩

theorem six_seed_defined (v : Variant) (h : ResetClosed v) (n : Nat) :
    (∃ c, run v n (blank A) = some c) ∧
    (∃ c, iter (stepWith (mirrorTable v)) n (blank A) = some c) := by
  obtain ⟨t,gs,k,ht,hr⟩ := section_defined v h n [] 1
  obtain ⟨u,gs',k',hu,hs⟩ := section_defined v h n [] 0
  have ha := chain v (seed_A v) hr
  have hb := chain v (seed_B v) hs
  rw [show 10+t=n+(10+t-n) by omega] at ha
  rw [show 5+u=n+(5+u-n) by omega] at hb
  obtain ⟨a,ha⟩ := prefix_defined v n (10+t-n) _ _ ha
  obtain ⟨b,hb⟩ := prefix_defined v n (5+u-n) _ _ hb
  have hm := mirror_run v n (blank B)
  rw [hb] at hm
  exact ⟨⟨a,ha⟩,⟨mirrorCfg b,hm⟩⟩

#print axioms launch_reset
#print axioms six_seed_defined
end BB6.Agent43.PairedGapSweep
