import H1142TemporalLanguage
import H1142CoreRound

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BB6.Agent6H1142.Interaction
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142

/-- Interleave a finite left script with a right script that may instead
supply a long safe unfinished excursion. Either case gives the required
minimum number of primitive source steps. -/
theorem partial_interleave (n k : Nat) (i : Phase) (q : Q) {l l' r : List Bool}
    (hl : Script (future n i) l l') (hr : RPartial k (rightFuture n i q) r) :
    ∃ m z, min (2*n) k ≤ m ∧ run0 p m (cfg q (r.headD false::l) r.tail) = some z := by
  induction n generalizing i q l l' r with
  | zero => exact ⟨0,_,by omega,rfl⟩
  | succ n ih =>
    change Script (pairAt i :: future n (nextPhase i)) l l' at hl
    change RPartial k ((q,(pairAt i).1) :: rightFuture n (nextPhase i) (pairAt i).2) r at hr
    cases hp : pairAt i with
    | mk a c =>
      rw [hp] at hl hr
      cases hr with
      | openRun he =>
        obtain ⟨z,hz⟩ := he l
        exact ⟨k,z,by omega,hz⟩
      | @cons _ _ _ _ midR kr hR hRs =>
        cases hl with
        | @cons _ _ _ _ midL _ kl hL hLs =>
          have hn := hR.output_nonempty
          cases midR with
          | nil => exact False.elim (hn rfl)
          | cons b r' =>
            obtain ⟨m,z,hm,hz⟩ := ih (nextPhase i) c hLs hRs
            refine ⟨kr+kl+m,z,?_,join0 (join0 (hR.2 l) (hL.2 b r')) hz⟩
            have := hR.1
            have := hL.1
            omega

theorem rightFuture_add (n m : Nat) (i : Phase) (q : Q) :
    rightFuture (n+m) i q = rightFuture n i q ++ rightFuture m (advance n i) (rightEnd n i q) := by
  induction n generalizing i q with
  | zero => simp [rightFuture,advance,rightEnd]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega]
    simp only [rightFuture,advance,rightEnd,List.cons_append,ih]

/-- A spatial certificate on the actual finite seed and all sufficiently
long periodic boundary scripts implies arbitrarily long runs on the
explicitly zero-padded source seed. The two padding lengths are allowed
to grow independently. -/
theorem source_of_blank_closed {L : List Pair → Prop} (hc : BlankClosed L)
    (seed : List Bool)
    (h : ∀ n, ∃ w, L w ∧ PrefixPlans seed (rightFuture (51*n) 0 2) w)
    (k : Nat) :
    ∃ z, run0 p k (cfg 2 ((seed++List.replicate k false).headD false ::
      leftShape 0 (List.replicate (6*k) false)) (seed++List.replicate k false).tail) = some z := by
  obtain ⟨w,hw,hp⟩ := h k
  have hr := prefix_partial hp (blank_partial hc k w hw [])
  rw [List.append_nil] at hr
  have hl := round_stock k 0 []
  rw [List.append_nil] at hl
  obtain ⟨m,z,hm,hz⟩ := partial_interleave (51*k) (k+seed.length) 0 2 hl hr
  exact run0_prefix (by omega : k ≤ m) hz

#print axioms partial_interleave
#print axioms source_of_blank_closed
end BB6.Agent6H1142.Interaction
