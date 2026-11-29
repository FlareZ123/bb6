import SweepPumping

namespace BB6Coverage.Agent26AffineSweep
open BB6Coverage Agent31Pump Agent50Zipper

theorem rep_add (P : List Bool) (a b : Nat) :
    rep P (a+b) = rep P a ++ rep P b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rep,ih,List.append_assoc]

theorem rep_mul (P : List Bool) (a k : Nat) :
    rep P (a*k) = rep (rep P a) k := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (a*k) a, rep_add, ih]
    rfl

/-- Rewrite a residue branch as a fixed word followed by a single
    synchronized repeated block, permitting multiplicative growth. -/
theorem rep_affine (P : List Bool) (a b k : Nat) :
    rep P (a*k+b) = rep P b ++ rep (rep P a) k := by
  rw [Nat.add_comm (a*k) b,rep_add,rep_mul]

/-- All-time source nonhalting from any closed parametric family.
    The successor index need not be k+1; it may depend on a residue
    class and can be chosen separately at each live section. -/
theorem never_of_invariant_family (p : PartialMachine)
    (family : Nat → Z0) (good : Nat → Prop) (entry : Nat)
    (first : run0 p entry ⟨0,[],[]⟩ = some (family 0))
    (startGood : good 0)
    (closed : ∀ k, good k → ∃ t j, 0 < t ∧ good j ∧
      run0 p t (family k) = some (family j))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ n, ∃ t j, n ≤ t ∧ good j ∧
      run0 p t ⟨0,[],[]⟩ = some (family j) := by
    intro n
    induction n with
    | zero => exact ⟨entry,0,by omega,startGood,first⟩
    | succ n ih =>
      obtain ⟨t,j,ht,hgood,hr⟩ := ih
      obtain ⟨u,k,hu,hk,hs⟩ := closed j hgood
      exact ⟨t+u,k,by omega,hk,join0 hr hs⟩
  intro n
  obtain ⟨t,j,ht,_,hr⟩ := arbitrary n
  have hz : (zrun p t Agent31Pump.start).map project = some (family j) :=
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

#print axioms rep_affine
#print axioms never_of_invariant_family
end BB6Coverage.Agent26AffineSweep
