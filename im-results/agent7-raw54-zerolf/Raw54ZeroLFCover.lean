import Raw54ZeroLFPump
import FARCheck
import WeightedTNF

namespace BB6.Agent7Raw54ZeroLF
open BB6Coverage
abbrev O := Raw54ZeroLFPump.O

def p : PartialMachine := FAR.fromCodes Raw54ZeroLFPump.codes

def Match (a : O) (c : Config) : Prop :=
  c.state.val = a.q ∧ FAR.Represents c a.l a.r

-- Every live transition of the explicit finite-table model agrees with the
-- original FAR table decoder. The undefined B1 query is never assumed live.
theorem table_agrees (q : Fin 6) (b : Bool) :
    (p (q,b)).bind (fun t => t.map (fun mv => (mv.next.val,mv.write,mv.right))) =
      Raw54ZeroLFPump.trans q.val b := by
  revert q b; decide

theorem step_sound (m : Machine) (hm : compatible p m)
    (a b : O) (c : Config) (h : Match a c)
    (e : Raw54ZeroLFPump.step a = some b) :
    ∃ d, rawStep m c = some d ∧ Match b d := by
  have he := table_agrees c.state (a.r.headD false)
  rw [h.1] at he
  unfold Raw54ZeroLFPump.step at e
  rw [← he] at e
  cases hp : p (c.state,a.r.headD false) with
  | none => rw [hp] at e; contradiction
  | some t =>
    cases t with
    | none => rw [hp] at e; contradiction
    | some mv =>
      simp only [hp,Option.bind_some,Option.map_some] at e
      have hs : readSlot c = (c.state,a.r.headD false) := Prod.ext rfl (FAR.rep_read h.2)
      have ht : rawStep m c = some (applyMove c mv) := by
        rw [rawStep,hs,hm _ _ hp]; rfl
      refine ⟨applyMove c mv, ht, ?_⟩
      cases hd : mv.right with
      | false =>
        simp [hd] at e
        subst b
        refine ⟨rfl, ?_⟩
        simpa only [Raw54ZeroLFPump.z, List.headD_eq_head?_getD] using FAR.rep_left h.2 mv hd
      | true =>
        simp [hd] at e
        subst b
        exact ⟨rfl, FAR.rep_right h.2 mv hd⟩

theorem run_sound (m : Machine) (hm : compatible p m)
    (n : Nat) (a b : O) (c : Config) (h : Match a c)
    (e : Raw54ZeroLFPump.run n a = some b) :
    ∃ d, run m n c = some d ∧ Match b d := by
  induction n generalizing a c with
  | zero => simp [Raw54ZeroLFPump.run] at e; subst b; exact ⟨c,rfl,h⟩
  | succ n ih =>
    cases hs : Raw54ZeroLFPump.step a with
    | none => simp [Raw54ZeroLFPump.run,hs] at e
    | some a' =>
      obtain ⟨d,hd,hd'⟩ := step_sound m hm a a' c h hs
      obtain ⟨f,hf,hf'⟩ := ih a' d hd' (by simpa [Raw54ZeroLFPump.run,hs] using e)
      refine ⟨f,?_,hf'⟩
      rw [show n+1=1+n by omega,run_append]
      simpa [run,hd] using hf

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  intro k
  obtain ⟨b,hb⟩ := Raw54ZeroLFPump.never k
  obtain ⟨d,hd,_⟩ := run_sound m hm k _ b blank ⟨rfl,FAR.rep_blank⟩ hb
  simp [hd]

theorem cover (B : Nat) : Cover (BB6.Agent13BlankDelay.WeightedBound B) p :=
  .leaf p (fun m hm => BB6.Agent13BlankDelay.weighted_never B m (never m hm))

#print axioms table_agrees
#print axioms never
#print axioms cover
end BB6.Agent7Raw54ZeroLF
