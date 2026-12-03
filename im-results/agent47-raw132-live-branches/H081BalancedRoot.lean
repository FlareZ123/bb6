import H081PairReturn
import H081MarkedPump

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump Agent50Zipper

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem balanced_entry_run :
    markedSectionRun 444 initialSection = some (20652,⟨[],1,[84,27]⟩) := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem balanced_entry :
    LiveAt 20653 ⟨0,[],[]⟩ (sect [] 1 [84,27]) :=
  live_join sect_entry (markedSectionRun_live balanced_entry_run)

/-- Only even first run and bottom not divisible by four remain.
No unproved macro model or compatibility assumption is hidden. -/
def HardBalancedClosure : Prop :=
  ∀ n m, BalancedPair n m → n%2=0 → m%4≠0 →
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b])

theorem balanced_return_of_hard (hc : HardBalancedClosure) (n m : Nat)
    (h : BalancedPair n m) :
    ∃ t a b, 0<t ∧ BalancedPair a b ∧
      LiveAt t (sect [] 1 [n,m]) (sect [] 1 [a,b]) := by
  by_cases hn : n%2=1
  · exact balanced_odd_return n m h hn
  · have he : n%2=0 := by omega
    by_cases hm : m%4=0
    · exact balanced_double_even_return n m h he hm
    · exact hc n m h he hm

theorem balanced_long_prefix (hc : HardBalancedClosure) (k : Nat) :
    ∃ t a b, k≤t ∧ BalancedPair a b ∧
      LiveAt t ⟨0,[],[]⟩ (sect [] 1 [a,b]) := by
  induction k with
  | zero =>
    exact ⟨20653,84,27,by decide,by unfold BalancedPair; decide,balanced_entry⟩
  | succ k ih =>
    obtain ⟨t,a,b,ht,hb,hl⟩ := ih
    obtain ⟨d,a',b',hd,hb',hl'⟩ := balanced_return_of_hard hc a b hb
    exact ⟨t+d,a',b',by omega,hb',live_join hl hl'⟩

/-- Proving the single remaining arithmetic closure immediately removes
all compatible completions of this literal from the nonhalting frontier. -/
theorem never_of_hard_balanced_closure (hc : HardBalancedClosure)
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_long_prefixes _ m hm
  intro k
  obtain ⟨t,a,b,ht,_,z,hz,_⟩ := balanced_long_prefix hc k
  exact ⟨t,z,ht,hz⟩

#print axioms balanced_entry
#print axioms never_of_hard_balanced_closure
end BB6Coverage.Agent47H081
