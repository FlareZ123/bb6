import Raw131F224

namespace BB6Coverage.Agent28Raw131F224
open BB6Coverage Agent31Pump Agent50Zipper

/-- Assign halt to every unspecified row. -/
def haltCompletion : Machine := fun s => (table s).getD none

theorem completionCompatible : compatible table haltCompletion := by
  intro s t h
  simp [haltCompletion,h]

theorem completionStep (z : Z) : (Agent50Zipper.step table z).map embed = rawStep haltCompletion (embed z) := by
  rw [rawStep,read_embed]
  unfold Agent50Zipper.step haltCompletion
  cases h : table (z.q,z.l.headD false) with
  | none => rfl
  | some tr => cases tr <;> simp [h,embed_move]

theorem completionRun (n : Nat) (z : Z) :
    (zrun table n z).map embed = run haltCompletion n (embed z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega,run_append]
    have h := completionStep z
    rw [← show run haltCompletion 1 (embed z) = rawStep haltCompletion (embed z) by rfl] at h
    rw [← h,show 1+n=n+1 by omega]
    cases he : Agent50Zipper.step table z with
    | none => simp [zrun,he]
    | some w => simpa [zrun,he] using ih w

/-- A reachable bad section supplies an actual halting compatible completion,
    not merely an undefined move in an unrelated prepared tape. -/
theorem bad_section_halts (k : Nat) (z : Z0)
    (hr : run0 table k ⟨0,[],[]⟩ = some z) (hs : Section z) (hb : Bad z.r) :
    run haltCompletion (k+4) blank = none := by
  obtain ⟨n,T,_,hq,hl⟩ := hs
  obtain ⟨R,hR⟩ := hb
  have hbad : run0 table 4 z = none := by
    cases z with
    | mk q l r =>
      dsimp at hq hl hR
      subst q l r
      exact badHalts _ _
  have hn : run0 table (k+4) ⟨0,[],[]⟩ = none := by rw [run0_add,hr]; exact hbad
  have hz : (zrun table (k+4) start).map project = none := (run_project _ _ _).trans hn
  have he : zrun table (k+4) start = none := by
    cases h : zrun table (k+4) start with
    | none => rfl
    | some w => simp [h] at hz
  rw [← start_embed,← completionRun,he]
  rfl

/-- Exact global decision obligation for F224. -/
theorem never_iff_no_bad_section :
    (∀ m : Machine, compatible table m → NeverHalts m) ↔
      (∀ k z, run0 table k ⟨0,[],[]⟩ = some z → Section z → ¬ Bad z.r) := by
  constructor
  · intro h k z hr hs hb
    have hn := h haltCompletion completionCompatible (k+4)
    rw [bad_section_halts k z hr hs hb] at hn
    simp at hn
  · intro h m hm
    exact never_of_no_bad_section h m hm

#print axioms never_iff_no_bad_section
end BB6Coverage.Agent28Raw131F224
