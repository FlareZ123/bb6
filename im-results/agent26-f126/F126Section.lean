import F126LeftPass

namespace BB6.Agent26F126Section
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent26F126GapDrain BB6.Agent26F126SweepTransducer BB6.Agent26F126RightPass BB6.Agent26F126LeftPass

private theorem pair_ones (k : Nat) : rep pair k = ones (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega]; rfl
private theorem ones_three (k : Nat) : one3++rep pair k = ones (2*k+3) := by
  rw [pair_ones]; rfl

/-- Complete source-linked arithmetic section. The two passes consume arbitrary
    finite sequences of unary blocks; all left tails remain exact. -/
inductive Section : List Bool → List Bool → Prop where
  | even (k : Nat) (L : List Bool) (phase : Bool) (base out : List Bool) (buf : List Nat)
      (hl : BB6.Agent26F126LeftPass.Pass false L [2*k+3] phase base buf)
      (hr : BB6.Agent26F126RightPass.Pass phase buf base out) :
      Section (one4++rep pair k++L) out
  | odd (k : Nat) (L : List Bool) (phase : Bool) (base out : List Bool) (buf : List Nat)
      (hl : BB6.Agent26F126LeftPass.Pass true L [2*k+3] phase base buf)
      (hr : BB6.Agent26F126RightPass.Pass phase buf base out) :
      Section (one3++rep pair k++L) out

theorem sound {a b : List Bool} (h : Section a b) :
    ∃ t, 0 < t ∧ run0 p t (rightBlank a) = some (rightBlank b) := by
  cases h with
  | even k L phase base out buf hl hr =>
    have h0 := start_even k L
    rw [ones_three] at h0
    obtain ⟨t,ht⟩ := BB6.Agent26F126LeftPass.sound hl
    obtain ⟨u,hu⟩ := BB6.Agent26F126RightPass.sound hr
    refine ⟨9+8*k+t+u,by omega,?_⟩
    exact join0 (join0 h0 ht) hu
  | odd k L phase base out buf hl hr =>
    have h0 : run0 p (8+8*k) (rightBlank (one3++rep pair k++L)) =
        some (leftConf true L [2*k+3]) := by
      change _ = some (frameF L (ones (2*k+3)))
      rw [← ones_three]
      exact start_odd k L
    obtain ⟨t,ht⟩ := BB6.Agent26F126LeftPass.sound hl
    obtain ⟨u,hu⟩ := BB6.Agent26F126RightPass.sound hr
    refine ⟨8+8*k+t+u,by omega,?_⟩
    exact join0 (join0 h0 ht) hu

def root : List Bool := one3++[false,false]++one6

theorem root_live : run0 p 40 ⟨0,[],[]⟩ = some (rightBlank root) := by decide

/-- An invariant of the arithmetic sections containing the actual blank-root
    section suffices for the full machine decision. No finite simulation bound
    or unproved assumption about the lengths of intermediate tapes is used. -/
theorem never_of_section_invariant (I : List Bool → Prop)
    (hroot : I root)
    (hclosed : ∀ w, I w → ∃ w', I w' ∧ Section w w')
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ n, ∃ t w, n ≤ t ∧ I w ∧
      run0 p t ⟨0,[],[]⟩ = some (rightBlank w) := by
    intro n
    induction n with
    | zero => exact ⟨40,root,by omega,hroot,root_live⟩
    | succ n ih =>
      obtain ⟨t,w,ht,hI,hr⟩ := ih
      obtain ⟨v,hIv,hs⟩ := hclosed w hI
      obtain ⟨u,hu,hs⟩ := sound hs
      exact ⟨t+u,v,by omega,hIv,join0 hr hs⟩
  intro n
  obtain ⟨t,w,ht,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some (rightBlank w) :=
    (run_project p t Agent31Pump.start).trans hr
  cases h : zrun p t Agent31Pump.start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound p m hm t Agent31Pump.start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

#print axioms sound
#print axioms root_live
#print axioms never_of_section_invariant
end BB6.Agent26F126Section
