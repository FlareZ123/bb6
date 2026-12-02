import H272CutCrossing
import H272PositiveClock

namespace H272CutUpper
open H272RankBound H272CutCarry H272CutFinish H272CutCrossing
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def AllChecks : Prop :=
  ∀ eps : Int, 1≤eps → eps≤13 → eps%2=1 → checkOffset eps (leaf eps)=true

theorem terminal_eq {a b : Int} (h : aStep a b=none) : b=a+3 := by
  unfold aStep at h
  split at h
  · assumption
  · repeat' first | split at h | contradiction

/-- Either a terminal exists, or an arithmetic prefix of arbitrary
    prescribed length exists. No computability assertion about the
    endpoint of the authentic trajectory is needed. -/
theorem prefix_or_terminal (n : Nat) :
    (∃ a b k r : Int, Reach 6 1 a b k r ∧ aStep a b=none) ∨
    (∃ a b r : Int, Reach 6 1 a b (n:Int) r) := by
  induction n with
  | zero => exact Or.inr ⟨6,1,0,.refl _ _⟩
  | succ n ih =>
    rcases ih with h | ⟨a,b,r,hr⟩
    · exact Or.inl h
    · cases hs : aStep a b with
      | none => exact Or.inl ⟨a,b,n,r,hr,hs⟩
      | some x =>
        obtain ⟨c,d,t⟩ := x
        have h1 : Reach a b c d 1 t := by
          simpa using Reach.step hs (Reach.refl c d)
        have h2 := H272Region.reach_trans hr h1
        exact Or.inr ⟨c,d,r+t,by simpa [Int.natCast_succ] using h2⟩

/-- A raw halt forces a finite arithmetic terminal. Otherwise sound
    positive-clock prefixes exceed the given finite raw halting time. -/
theorem raw_halt_terminal {k : Nat} (hk : HaltsAfter H272Frontier.machine k) :
    ∃ a n r : Int, Reach 6 1 a (a+3) n r := by
  rcases prefix_or_terminal (k+1) with ⟨a,b,n,r,hr,hh⟩ | ⟨a,b,r,hr⟩
  · have he := terminal_eq hh
    exact ⟨a,n,r,he ▸ hr⟩
  · have hi : H272RankBound.Inv 6 1 := by unfold H272RankBound.Inv; decide
    obtain ⟨t,ht,hclock⟩ := H272MapSound.reach_sound hr hi
    have hc := H272PositiveClock.reach_clock_lower hi hr
    have hstart : H272Tape.Runs 35 H272Tape.blankCfg (H272MapSound.cfg 6 1) :=
      H272Tape.Init
    have hrun := H272Tape.seq hstart ht
    obtain ⟨p,hp⟩ := H272Frontier.run_transport 0 hrun
    rw [H272Frontier.blank_eq] at hp
    have hle : k+1≤35+t := by omega
    have he : 35+t=(k+1)+(35+t-(k+1)) := by omega
    rw [he,H272Frontier.run_add,hk.2] at hp
    contradiction

/-- Same generous primitive-score bound as the exact-endpoint proof,
    but for an arbitrary terminal with rank below M. -/
theorem arbitrary_bounded_cost {a n r : Int} {t : Nat}
    (h : Reach 6 1 a (a+3) n r) (hm : a+(a+3)≤M)
    (clock : 6*(t:Int)=6*35+2*(a*a-36)+r+6*(a*a+7*a+41)) :
    t+2≤2^280 := by
  have hi : H272RankBound.Inv 6 1 := by unfold H272RankBound.Inv; decide
  have ha := H272MapSound.reach_inv h hi
  unfold H272RankBound.Inv at ha
  have hn := reach_rank h
  have hc := reach_cost_bound h hi hm
  have hnM : n≤M := by omega
  have hK : 0≤K := by decide
  have htot := Int.le_trans hc (Int.mul_le_mul_of_nonneg_right hnM hK)
  have hM : 0≤M := by decide
  have ham : a≤M := by omega
  have hsq : a*a≤M*M :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right ham (by omega))
      (Int.mul_le_mul_of_nonneg_left ham hM)
  unfold M K at *
  omega

theorem raw_halt_bound_of_windows (checks : WindowSafe) {k : Nat}
    (hk : HaltsAfter H272Frontier.machine k) : k+2≤2^280 := by
  obtain ⟨a,n,r,hr⟩ := raw_halt_terminal hk
  have hm := terminal_bound_of_windows checks hr (show aStep a (a+3)=none by simp [aStep])
  obtain ⟨t,c,ht,hh,hclock⟩ := H272MapSound.halts_of_reach hr
  have hb := arbitrary_bounded_cost hr hm hclock
  obtain ⟨p,hp⟩ := H272Frontier.run_transport 0 ht
  rw [H272Frontier.blank_eq] at hp
  have hhalt : HaltsAfter H272Frontier.machine t :=
    ⟨by simp [hp],by rw [BB6Coverage.run,hp]; exact (H272Frontier.step_transport c p).2 hh⟩
  have he := halting_time_unique H272Frontier.machine k t hk hhalt
  omega

theorem weighted_of_windows (checks : WindowSafe) (B : Nat) (hb : 2^280≤B) :
    WeightedBound B H272EndpointCover.h272 := by
  intro k d hk hd
  have hbound := raw_halt_bound_of_windows checks hk
  have hdelay := H272EndpointCover.delay_bound d hd
  omega

theorem cover_of_windows (checks : WindowSafe) (B : Nat) (hb : 2^280≤B) :
    Cover (WeightedBound B) (forgetHaltRows H272EndpointCover.h272) := by
  apply Cover.leaf
  intro m hc
  cases hm : m (3,true) with
  | none =>
    have he : m=H272EndpointCover.h272 := by
      funext s
      by_cases hs : s=(3,true)
      · subst s
        exact hm.trans H272EndpointCover.halt_row.symm
      · obtain ⟨mv,hv⟩ := H272EndpointCover.ordinary_rows s hs
        exact (hc s _ (by simp [forgetHaltRows,hv])).trans hv.symm
    rw [he]
    exact weighted_of_windows checks B hb
  | some mv =>
    apply weighted_never
    apply all_ordinary_never
    intro s
    by_cases hs : s=(3,true)
    · subst s
      exact ⟨mv,hm⟩
    · obtain ⟨v,hv⟩ := H272EndpointCover.ordinary_rows s hs
      exact ⟨v,hc s _ (by simp [forgetHaltRows,hv])⟩

theorem windows_of_checks (checks : AllChecks) : WindowSafe := by
  intro eps a s0 a0 t b es fs he ha ha0 hb hback hfor hes hfs
  exact offset_sound ⟨he.1,he.2.1⟩ ha ha0 hb hback hfor hes hfs
    (checks eps he.1 he.2.1 he.2.2)

theorem raw_halt_bound (checks : AllChecks) {k : Nat}
    (hk : HaltsAfter H272Frontier.machine k) : k+2≤2^280 :=
  raw_halt_bound_of_windows (windows_of_checks checks) hk

theorem weighted (checks : AllChecks) (B : Nat) (hb : 2^280≤B) :
    WeightedBound B H272EndpointCover.h272 :=
  weighted_of_windows (windows_of_checks checks) B hb

theorem cover (checks : AllChecks) (B : Nat) (hb : 2^280≤B) :
    Cover (WeightedBound B) (forgetHaltRows H272EndpointCover.h272) :=
  cover_of_windows (windows_of_checks checks) B hb

#print axioms raw_halt_terminal
#print axioms arbitrary_bounded_cost
#print axioms raw_halt_bound
#print axioms cover
end H272CutUpper
