import H272ResetSweep

namespace H272Region

/-- Check a whole reset sequence by shifting the same input interval
    into every sweep's domain. No source word is replayed. -/
def phaseCheckFrom (r : ResetSummary) (a d : Int) : List ResetSummary → Bool
  | [] => decide (a=r.toA ∧ d=r.ds)
  | f::fs => decide (a=f.fromA) && resetContain r f d &&
      phaseCheckFrom r f.toA (d+f.ds) fs

def phaseCheck (r : ResetSummary) (fs : List ResetSummary) : Bool :=
  phaseCheckFrom r r.fromA 0 fs

theorem phase_from_sound {r : ResetSummary} {a d : Int} {fs : List ResetSummary}
    (hg : ∀ f∈fs, f.Sound) (hc : phaseCheckFrom r a d fs = true)
    {s : Int} (hs : r.Dom s) :
    Rch (resetPoint a (s+d)) (resetPoint r.toA (s+r.ds)) := by
  induction fs generalizing a d with
  | nil =>
    simp [phaseCheckFrom] at hc
    rw [hc.1,hc.2]
    exact rch_refl _
  | cons f fs ih =>
    simp only [phaseCheckFrom,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨ha,hf⟩,ht⟩ := hc
    have hd := reset_contain_sound hf hs
    have hp := hg f (by simp) _ hd
    rw [←ha] at hp
    rw [Int.add_assoc] at hp
    exact rch_trans hp (ih (fun g h => hg g (by simp [h])) ht)

theorem phase_sound {r : ResetSummary} {fs : List ResetSummary}
    (hg : ∀ f∈fs, f.Sound) (hc : phaseCheck r fs = true) : r.Sound := by
  intro s hs
  simpa using phase_from_sound hg hc hs

/-- Convenient proof-list constructors: no search or arithmetic in the
    membership proof for the list of already checked sweeps. -/
theorem all_nil : ∀ f∈([] : List ResetSummary), f.Sound := by simp
theorem all_cons {f : ResetSummary} {fs : List ResetSummary}
    (hf : f.Sound) (hs : ∀ g∈fs, g.Sound) : ∀ g∈f::fs, g.Sound := by
  intro g h
  simp only [List.mem_cons] at h
  rcases h with e|h
  · subst g; exact hf
  · exact hs g h

/-- A whole phase, possibly repeated billions of times, requires one
    interval-containment pass plus constant-cost endpoint arithmetic. -/
theorem phase_use_sound {r : ResetSummary} {fs : List ResetSummary}
    {a s c t : Int} {n : Nat}
    (hg : ∀ f∈fs, f.Sound) (hc : phaseCheck r fs = true)
    (hu : resetUse r a s c t n = true) :
    Rch (resetPoint a s) (resetPoint c t) :=
  reset_use_sound (phase_sound hg hc) hu

#print axioms phase_sound
#print axioms phase_use_sound
end H272Region
