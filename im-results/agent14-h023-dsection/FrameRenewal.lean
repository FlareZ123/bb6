import FrontierLocality

namespace H023.Frontier

/-- Two configurations agree on the entire right ray, control and
    scanned bit, and on the first `n` left-ray cells. -/
def FrameAgree (c c' : Cfg) (n : Nat) : Prop :=
  c.q = c'.q ∧ c.a = c'.a ∧ c.r = c'.r ∧
  ∀ i, i < n → c.l i = c'.l i

def tailAt (s : Stream) (n : Nat) : Stream := fun i => s (n+i)

theorem patch_split (s : Stream) (n : Nat) : patch s n (tailAt s n) = s := by
  funext i
  by_cases hi : i<n
  · simp [patch,hi]
  · have he : n+(i-n)=i := by omega
    simp [patch,hi,tailAt,he]

theorem cfgPatch_split (c : Cfg) (n : Nat) :
    cfgPatch c n (tailAt c.l n) = c := by
  cases c
  simp [cfgPatch,patch_split]

/-- Every realization of the output frame belongs to the input cylinder
    if the fixed output prefix is at least as long as the input prefix. -/
theorem frame_renew {c c' : Cfg} {n m : Nat}
    (h : FrameAgree c c' n) (hm : n ≤ m) (tail : Stream) :
    ∃ tail', cfgPatch c' m tail = cfgPatch c n tail' := by
  refine ⟨tailAt (patch c'.l m tail) n, ?_⟩
  rcases h with ⟨hq,ha,hr,hl⟩
  cases c with | mk q l a r =>
    cases c' with | mk q' l' a' r' =>
      dsimp at hq ha hr hl
      subst q'; subst a'; subst r'
      simp only [cfgPatch, Cfg.mk.injEq, true_and, and_true]
      funext i
      by_cases hi : i<n
      · have him : i<m := by omega
        simp [patch,hi,him,hl i hi]
      · have he : n+(i-n)=i := by omega
        simp [patch,hi,tailAt,he]

/-- The more general counted macro statement: no per-move path
    certificate is needed if arbitrary-tail transport is already proved. -/
theorem frame_step {c c' : Cfg} {n m t : Nat}
    (h : FrameAgree c c' n) (hm : n ≤ m)
    (transport : ∀ tail, run t (cfgPatch c n tail) =
      some (cfgPatch c' m tail)) :
    ∀ tail, ∃ tail', run t (cfgPatch c n tail) =
      some (cfgPatch c n tail') := by
  intro tail
  obtain ⟨tail',he⟩ := frame_renew h hm tail
  exact ⟨tail', (transport tail).trans (congrArg some he)⟩

theorem frame_iterate {c : Cfg} {n t : Nat}
    (renew : ∀ tail, ∃ tail', run t (cfgPatch c n tail) =
      some (cfgPatch c n tail')) :
    ∀ k tail, ∃ tail', run (k*t) (cfgPatch c n tail) =
      some (cfgPatch c n tail') := by
  intro k
  induction k with
  | zero =>
    intro tail
    exact ⟨tail,by simp [run]⟩
  | succ k ih =>
    intro tail
    obtain ⟨u,hu⟩ := ih tail
    obtain ⟨v,hv⟩ := renew u
    refine ⟨v,?_⟩
    rw [Nat.succ_mul,run_add,hu]
    exact hv

/-- Positive-time closure of an arbitrary-tail cylinder excludes
    every failed query, without any bound on time or tail length. -/
theorem live_of_renew {c : Cfg} {n t : Nat} (ht : 0 < t)
    (renew : ∀ tail, ∃ tail', run t (cfgPatch c n tail) =
      some (cfgPatch c n tail')) :
    ∀ tail k, run k (cfgPatch c n tail) ≠ none := by
  intro tail k hk
  obtain ⟨u,hu⟩ := frame_iterate renew k tail
  have hle : k ≤ k*t := by
    calc
      k = k*1 := by simp
      _ ≤ k*t := Nat.mul_le_mul_left k (by omega)
  have he : k*t=k+(k*t-k) := by omega
  rw [he,run_add,hk] at hu
  contradiction

theorem live_of_frame_transport {c c' : Cfg} {n m t : Nat}
    (ht : 0 < t) (h : FrameAgree c c' n) (hm : n ≤ m)
    (transport : ∀ tail, run t (cfgPatch c n tail) =
      some (cfgPatch c' m tail)) :
    ∀ tail k, run k (cfgPatch c n tail) ≠ none :=
  live_of_renew ht (frame_step h hm transport)

theorem SafePath.live_of_frame {c c' : Cfg} {n m t : Nat}
    (path : SafePath c n t c' m)
    (ht : 0 < t) (h : FrameAgree c c' n) (hm : n ≤ m) :
    ∀ k, run k c ≠ none := by
  intro k
  have hh := live_of_frame_transport ht h hm path.run_patch (tailAt c.l n) k
  simpa only [cfgPatch_split] using hh

/-- Any successfully reached framed configuration suffices to decide
    the earlier configuration as nonhalting. -/
theorem live_of_reached_frame {start c c' : Cfg} {s n m t : Nat}
    (entry : run s start = some c)
    (path : SafePath c n t c' m)
    (ht : 0 < t) (h : FrameAgree c c' n) (hm : n ≤ m) :
    ∀ k, run k start ≠ none := by
  intro k hk
  by_cases hsk : s ≤ k
  · have he : k = s+(k-s) := by omega
    rw [he,run_add,entry] at hk
    exact path.live_of_frame ht h hm _ hk
  · have he : s = k+(s-k) := by omega
    rw [he,run_add,hk] at entry
    contradiction

#print axioms frame_step
#print axioms live_of_frame_transport
#print axioms SafePath.live_of_frame
#print axioms live_of_reached_frame

end H023.Frontier
