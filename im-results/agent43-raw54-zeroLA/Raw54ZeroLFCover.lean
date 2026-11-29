import Raw54ZeroLFCounter
import FARCheck
import WeightedTNF

namespace BB6.Agent43Raw54ZeroLF
open BB6Coverage

abbrev O := Raw54ZeroLFCounter.O

def p : PartialMachine :=
  FAR.fromCodes [7, 9, 11, 24, 13, 3, 14, 16, 21, 0, 3, 8]

def Match (a : O) (c : Config) : Prop :=
  c.state.val = a.q ∧ FAR.Represents c a.l a.r

theorem table_agrees (q : Fin 6) (b : Bool) :
    (p (q, b)).bind (fun t => t.map (fun mv => (mv.next.val, mv.write, mv.right))) =
      Raw54ZeroLFCounter.trans q.val b := by
  revert q b
  decide

theorem step_sound (m : Machine) (hm : compatible p m)
    (a b : O) (c : Config) (h : Match a c)
    (e : Raw54ZeroLFCounter.step a = some b) :
    ∃ d, rawStep m c = some d ∧ Match b d := by
  have he := table_agrees c.state (a.r.headD false)
  rw [h.1] at he
  unfold Raw54ZeroLFCounter.step at e
  rw [← he] at e
  cases hp : p (c.state, a.r.headD false) with
  | none => rw [hp] at e; contradiction
  | some t =>
    cases t with
    | none => rw [hp] at e; contradiction
    | some mv =>
      simp only [hp, Option.bind_some, Option.map_some] at e
      have hs : readSlot c = (c.state, a.r.headD false) :=
        Prod.ext rfl (FAR.rep_read h.2)
      have ht : rawStep m c = some (applyMove c mv) := by
        rw [rawStep, hs, hm _ _ hp]
        rfl
      refine ⟨applyMove c mv, ht, ?_⟩
      cases hd : mv.right with
      | false =>
        simp [hd] at e
        subst b
        refine ⟨rfl, ?_⟩
        simpa only [Raw54ZeroLFCounter.z, List.headD_eq_head?_getD] using
          FAR.rep_left h.2 mv hd
      | true =>
        simp [hd] at e
        subst b
        exact ⟨rfl, FAR.rep_right h.2 mv hd⟩

theorem run_sound (m : Machine) (hm : compatible p m)
    (n : Nat) (a b : O) (c : Config) (h : Match a c)
    (e : Raw54ZeroLFCounter.run n a = some b) :
    ∃ d, run m n c = some d ∧ Match b d := by
  induction n generalizing a c with
  | zero =>
    simp [Raw54ZeroLFCounter.run] at e
    subst b
    exact ⟨c, rfl, h⟩
  | succ n ih =>
    cases hs : Raw54ZeroLFCounter.step a with
    | none => simp [Raw54ZeroLFCounter.run, hs] at e
    | some a' =>
      obtain ⟨d, hd, hd'⟩ := step_sound m hm a a' c h hs
      obtain ⟨f, hf, hf'⟩ := ih a' d hd' (by simpa [Raw54ZeroLFCounter.run, hs] using e)
      refine ⟨f, ?_, hf'⟩
      rw [show n + 1 = 1 + n by omega, run_append]
      simpa [run, hd] using hf

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro k
  obtain ⟨b, hb⟩ := Raw54ZeroLFCounter.never k
  obtain ⟨d, hd, _⟩ := run_sound m hm k _ b blank ⟨rfl, FAR.rep_blank⟩ hb
  simp [hd]

theorem cover (B : Nat) :
    Cover (BB6.Agent13BlankDelay.WeightedBound B) p :=
  .leaf p (fun m hm =>
    BB6.Agent13BlankDelay.weighted_never B m (never m hm))

#print axioms table_agrees
#print axioms never
#print axioms cover

end BB6.Agent43Raw54ZeroLF
