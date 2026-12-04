import FrontierLocality

namespace H023.Frontier

/-- A frame may be re-entered when its visible cells agree and the
    original arbitrary suffix is at least as far away as before. -/
theorem frame_repatch (c c' : Cfg) (n n' : Nat)
    (hq : c'.q = c.q) (ha : c'.a = c.a) (hr : c'.r = c.r)
    (hn : n ≤ n') (hl : ∀ i < n, c'.l i = c.l i) (tail : Stream) :
    ∃ tail', cfgPatch c' n' tail = cfgPatch c n tail' := by
  let tail' : Stream := fun i => patch c'.l n' tail (i+n)
  refine ⟨tail', ?_⟩
  have he : patch c'.l n' tail = patch c.l n tail' := by
    funext i
    by_cases hi : i < n
    · have hi' : i < n' := by omega
      simp [patch,hi,hi',hl i hi]
    · have hh : i-n+n=i := by omega
      simp only [patch,hi,ite_false,tail']
      simp [hh]
  unfold cfgPatch
  rw [hq,ha,hr,he]

/-- Every member of a cylinder returns to the same cylinder in exactly
    t successful moves.  No hypothesis on the hidden suffix is needed. -/
theorem frame_block {c c' : Cfg} {n n' t : Nat}
    (path : SafePath c n t c' n')
    (hq : c'.q = c.q) (ha : c'.a = c.a) (hr : c'.r = c.r)
    (hn : n ≤ n') (hl : ∀ i < n, c'.l i = c.l i) :
    ∀ tail, ∃ tail', run t (cfgPatch c n tail) =
      some (cfgPatch c n tail') := by
  intro tail
  obtain ⟨tail',he⟩ := frame_repatch c c' n n' hq ha hr hn hl tail
  exact ⟨tail', (path.run_patch tail).trans (congrArg some he)⟩

theorem frame_never_halts {c c' : Cfg} {n n' t : Nat}
    (path : SafePath c n t c' n')
    (ht : 0 < t)
    (hq : c'.q = c.q) (ha : c'.a = c.a) (hr : c'.r = c.r)
    (hn : n ≤ n') (hl : ∀ i < n, c'.l i = c.l i) :
    ∀ m tail, run m (cfgPatch c n tail) ≠ none := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro tail
    obtain ⟨tail',hb⟩ := frame_block path hq ha hr hn hl tail
    by_cases hm : m < t
    · intro he
      have hh : m+(t-m)=t := by omega
      rw [← hh, run_add, he] at hb
      simp at hb
    · have hh : t+(m-t)=m := by omega
      rw [← hh,run_add,hb]
      simpa using ih (m-t) (by omega) tail'

#print axioms frame_never_halts
end H023.Frontier
