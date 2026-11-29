import Raw54OneRACarry
import FARCheck
import WeightedTNF

namespace BB6.Agent7Raw54OneRA
open BB6Coverage
abbrev V := Raw54OneRACarry.V
abbrev O := Raw54OneRACarry.O

def p (v : V) : PartialMachine := FAR.fromCodes (Raw54OneRACarry.codes v)

def Match (a : O) (c : Config) : Prop :=
  c.state.val = a.q ∧ FAR.Represents c a.l a.r

-- Every live transition of the explicit finite-table model agrees with the
-- original FAR table decoder. The undefined F0 query is never assumed live.
theorem table_agrees (v : V) (q : Fin 6) (b : Bool) :
    (p v (q,b)).bind (fun t => t.map (fun mv => (mv.next.val,mv.write,mv.right))) =
      Raw54OneRACarry.trans v q.val b := by
  cases v <;> revert q b <;> decide

theorem step_sound (v : V) (m : Machine) (hm : compatible (p v) m)
    (a b : O) (c : Config) (h : Match a c)
    (e : Raw54OneRACarry.step v a = some b) :
    ∃ d, rawStep m c = some d ∧ Match b d := by
  have he := table_agrees v c.state (a.r.headD false)
  rw [h.1] at he
  unfold Raw54OneRACarry.step at e
  rw [← he] at e
  cases hp : p v (c.state,a.r.headD false) with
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
        simpa only [Raw54OneRACarry.z, List.headD_eq_head?_getD] using FAR.rep_left h.2 mv hd
      | true =>
        simp [hd] at e
        subst b
        exact ⟨rfl, FAR.rep_right h.2 mv hd⟩

theorem run_sound (v : V) (m : Machine) (hm : compatible (p v) m)
    (n : Nat) (a b : O) (c : Config) (h : Match a c)
    (e : Raw54OneRACarry.run v n a = some b) :
    ∃ d, run m n c = some d ∧ Match b d := by
  induction n generalizing a c with
  | zero => simp [Raw54OneRACarry.run] at e; subst b; exact ⟨c,rfl,h⟩
  | succ n ih =>
    cases hs : Raw54OneRACarry.step v a with
    | none => simp [Raw54OneRACarry.run,hs] at e
    | some a' =>
      obtain ⟨d,hd,hd'⟩ := step_sound v m hm a a' c h hs
      obtain ⟨f,hf,hf'⟩ := ih a' d hd' (by simpa [Raw54OneRACarry.run,hs] using e)
      refine ⟨f,?_,hf'⟩
      rw [show n+1=1+n by omega,run_append]
      simpa [run,hd] using hf

theorem never (v : V) (m : Machine) (hm : compatible (p v) m) : NeverHalts m := by
  intro k
  obtain ⟨b,hb⟩ := Raw54OneRACarry.never v k
  obtain ⟨d,hd,_⟩ := run_sound v m hm k _ b blank ⟨rfl,FAR.rep_blank⟩ hb
  simp [hd]

theorem cover (v : V) (B : Nat) : Cover (BB6.Agent13BlankDelay.WeightedBound B) (p v) :=
  .leaf (p v) (fun m hm => BB6.Agent13BlankDelay.weighted_never B m (never v m hm))

#print axioms table_agrees
#print axioms never
#print axioms cover
end BB6.Agent7Raw54OneRA
