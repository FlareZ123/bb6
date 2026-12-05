import Raw134RDPumpStages
import SparseBlankDelay
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw134RDPump
open BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent13BlankDelay

/-- Positive-time progress on zero-padded tape representatives transports
to authentic blank-root nonhalting for every compatible completion. -/
theorem never_of_invariant (p : PartialMachine) (I : Z0 → Prop)
    (root : ∃ t z, Reach p t ⟨0,[],[]⟩ z ∧ I z)
    (progress : ∀ z, I z → ∃ k z', 0 < k ∧ Reach p k z z' ∧ I z')
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  have arbitrary : ∀ n : Nat, ∃ t z, n ≤ t ∧ Reach p t ⟨0,[],[]⟩ z ∧ I z := by
    intro n
    induction n with
    | zero =>
      obtain ⟨t,z,h,hi⟩ := root
      exact ⟨t,z,by omega,h,hi⟩
    | succ n ih =>
      obtain ⟨t,z,ht,h,hi⟩ := ih
      obtain ⟨k,z',hk,hk',hi'⟩ := progress z hi
      exact ⟨t+k,z',by omega,reach_join h hk',hi'⟩
  intro n
  obtain ⟨t,z,ht,h,_⟩ := arbitrary n
  obtain ⟨v,hv,_⟩ := h
  have hz : (zrun p t start).map project = some v :=
    (run_project p t start).trans hv
  cases h : zrun p t start with
  | none => simp [h] at hz
  | some u =>
    have H := zrun_sound p m hm t start u h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

theorem never_of_padded_growth (p : PartialMachine) (family : Nat → Z0)
    (entry : Nat) (cost : Nat → Nat)
    (first : Reach p entry ⟨0,[],[]⟩ (family 0))
    (positive : ∀ n, 0 < cost n)
    (growth : ∀ n, Reach p (cost n) (family n) (family (n+1)))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_invariant p (fun z => ∃ n, z=family n) _ _ m hm
  · exact ⟨entry,family 0,first,0,rfl⟩
  · rintro z ⟨n,rfl⟩
    exact ⟨cost n,family (n+1),positive n,growth n,n+1,rfl⟩

theorem weighted_of_padded_never (p : PartialMachine)
    (h : ∀ m, compatible p m → NeverHalts m) (B : Nat) :
    Cover (WeightedBound B) p := by
  apply Cover.leaf
  intro m hm k d hk hd
  have hn := h m hm (k+1)
  rw [hk.2] at hn
  contradiction

namespace Row4
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_padded_growth p B0 3748 cost first (by intro n; unfold cost; omega) growth m hm
theorem cover : Cover (WeightedBound 210002) p := weighted_of_padded_never p never 210002
#print axioms cover
end Row4

namespace Row13
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_padded_growth p B0 3908 cost first (by intro n; unfold cost; omega) growth m hm
theorem cover : Cover (WeightedBound 210002) p := weighted_of_padded_never p never 210002
#print axioms cover
end Row13

namespace Row24
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_padded_growth p B0 4408 cost first (by intro n; unfold cost; omega) growth m hm
theorem cover : Cover (WeightedBound 210002) p := weighted_of_padded_never p never 210002
#print axioms cover
end Row24

namespace Row32
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_padded_growth p B0 4078 cost first (by intro n; unfold cost; omega) growth m hm
theorem cover : Cover (WeightedBound 210002) p := weighted_of_padded_never p never 210002
#print axioms cover
end Row32
end BB6Coverage.Agent1Raw134RDPump
