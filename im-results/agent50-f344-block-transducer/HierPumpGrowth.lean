import HierPumpEndpoint
import BlankPadding

namespace BB6.Agent50F344Finite
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller BB6.Agent50HierBlock

theorem padded_step_eq (cert : Good table 2048 pumpSummary) (L : List Bool) :
    EqExec ⟨1,pumpWindow++L,[]⟩ ⟨1,(pumpWindow++pumpWord)++L,[]⟩ := by
  let a : Z0 := ⟨1,pumpWindow++L,List.replicate 1895 false⟩
  let b : Z0 := ⟨1,(pumpWindow++pumpWord)++L,List.replicate 355 false⟩
  have h : Exec a b := ⟨pumpPeriod,by decide,padded_period_of_summary cert L⟩
  have ha : ZEq a ⟨1,pumpWindow++L,[]⟩ := ⟨rfl,word_refl _,word_symm (word_append_zeros [] 1895)⟩
  have hb : ZEq b ⟨1,(pumpWindow++pumpWord)++L,[]⟩ := ⟨rfl,word_refl _,word_symm (word_append_zeros [] 355)⟩
  exact eqExec_padding ha hb (exec_eq h)

theorem pump_family_step (cert : Good table 2048 pumpSummary) (L : List Bool) (k : Nat) :
    EqExec (pumpFamily 1 pumpWindow pumpWord L k) (pumpFamily 1 pumpWindow pumpWord L (k+1)) := by
  simpa only [pumpFamily,pumpTail,List.append_assoc] using padded_step_eq cert (pumpTail pumpWord L k)

theorem eq_growth_live (family : Nat → Z0)
    (first : EqExec ⟨0,[],[]⟩ (family 0))
    (growth : ∀ k, EqExec (family k) (family (k+1))) :
    ∀ k, ∃ t z, k≤t ∧ run0 table t ⟨0,[],[]⟩=some z ∧ ZEq z (family k) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨t,z,ht,hr,he⟩ := first
    exact ⟨t,z,by omega,hr,he⟩
  | succ k ih =>
    obtain ⟨t,z,ht,hr,he⟩ := ih
    obtain ⟨m,u,hm,hu,he'⟩ := growth k
    obtain ⟨v,hv,hve⟩ := run0_eq table m (zeq_symm he) hu
    exact ⟨t+m,v,by omega,join0 hr hv,zeq_trans (zeq_symm hve) he'⟩

#print axioms padded_step_eq
#print axioms pump_family_step
#print axioms eq_growth_live
end BB6.Agent50F344Finite
