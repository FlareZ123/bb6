import Raw56LEStutter

namespace BB6.Agent4Raw56.LEStutter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def haltFill (p : PartialMachine) : Machine := fun s => (p s).bind id

theorem haltFill_compatible (p : PartialMachine) : compatible p (haltFill p) := by
  intro s t h
  simp [haltFill,h]

theorem haltFill_step (p : PartialMachine) (z : Z) :
    (Agent50Zipper.step p z).map embed = rawStep (haltFill p) (embed z) := by
  rw [rawStep,read_embed]
  unfold Agent50Zipper.step haltFill
  cases h : (p (z.q,z.l.headD false)).bind id with
  | none => rfl
  | some mv => simp [embed_move]

theorem haltFill_run (p : PartialMachine) (n : Nat) (z : Z) :
    (zrun p n z).map embed = run (haltFill p) n (embed z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,run_append]
    have h : run (haltFill p) 1 (embed z) = (Agent50Zipper.step p z).map embed := by
      rw [haltFill_step]; rfl
    rw [h]
    rw [show 1+n=n+1 by omega]
    simp only [zrun]
    cases he : Agent50Zipper.step p z with
    | none => rfl
    | some w => exact ih w

theorem universal_live (p : PartialMachine) : (∀ m, compatible p m → NeverHalts m) ↔ Live p := by
  constructor
  · intro h n
    have hn := h (haltFill p) (haltFill_compatible p) n
    have hr := haltFill_run p n start
    rw [start_embed] at hr
    rw [← hr] at hn
    cases he : zrun p n start with
    | none => simp [he] at hn
    | some w =>
      refine ⟨project w,?_⟩
      have hp := run_project p n start
      rw [he] at hp
      exact hp.symm
  · exact live_never p

theorem universal_iff (f : Family) :
    (∀ m, compatible (table f false) m → NeverHalts m) ↔
    (∀ m, compatible (table f true) m → NeverHalts m) := by
  rw [universal_live,universal_live,live_iff]

#print axioms universal_live
#print axioms universal_iff
end BB6.Agent4Raw56.LEStutter
