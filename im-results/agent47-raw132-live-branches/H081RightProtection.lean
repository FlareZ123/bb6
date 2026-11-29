import H081ShortBlocks

namespace BB6Coverage.Agent47H081

def SmallEven (n : Nat) : Prop := n=6 ∨ n=8

def NoInnerEven : List Nat → Prop
  | [] => True
  | n::R => (R≠[] → ¬ SmallEven n) ∧ NoInnerEven R

theorem inner_even_tail {R : List Nat} (h : NoInnerEven R) : NoInnerEven R.tail := by
  cases R with
  | nil => trivial
  | cons n R => exact h.2

theorem inner_even_front {R : List Nat} (h : NoInnerEven R) (ht : R.tail≠[]) : ¬ SmallEven (R.headD 0) := by
  cases R with
  | nil => exact False.elim (ht rfl)
  | cons n R => exact h.1 ht

/-- A protected nonbottom 6 or 8 can be on top, or at depth two while
    the next operation removes the first run by a transfer or consumes
    both runs by an odd sweep. All deeper nonbottom runs avoid 6 and 8. -/
structure RightProtected (s : Section) : Prop where
  deep : NoInnerEven s.right.tail.tail
  second : SmallEven (s.right.tail.headD 0) → s.right.tail.tail≠[] →
    s.gap=2 ∨ (s.gap=1 ∧ s.right.headD 0%2=1)
  first : s.gap=1 → SmallEven (s.right.headD 0) → s.right.tail≠[] → No00 s.left

/-- Precisely the reset which could create an unprotected small even
    nonbottom run. If b=1 the new run is exposed by phase two; if b=0
    and a is odd, the new run is consumed by the same odd sweep. -/
def DangerousReset (s : Section) : Prop := s.gap=3 ∧
  (s.right.headD 0=3 ∨ s.right.headD 0=5) ∧ s.right.tail≠[] ∧
  s.left.headD 0≠0 ∧ s.left.tail.headD 0≠1 ∧
  (s.left.tail.headD 0≠0 ∨ s.left.headD 0%2=0)

theorem protected_tail {s : Section} (h : RightProtected s)
    (hp : ¬ (s.gap=2 ∨ (s.gap=1 ∧ s.right.headD 0%2=1))) : NoInnerEven s.right.tail := by
  cases hr : s.right.tail with
  | nil => trivial
  | cons n R =>
    refine ⟨fun hR hn => hp (h.second (by simpa only [hr,List.headD_cons] using hn) (by simpa only [hr,List.tail_cons] using hR)),?_⟩
    simpa only [hr,List.tail_cons] using h.deep

theorem protected_simple (L : List Nat) (g : Nat) (R : List Nat) (h : NoInnerEven R.tail)
    (hp : g=1 → SmallEven (R.headD 0) → R.tail≠[] → No00 L) : RightProtected ⟨L,g,R⟩ := by
  refine ⟨inner_even_tail h,?_,hp⟩
  intro hn ht
  exact False.elim (inner_even_front h ht hn)

theorem protected_reset {s : Section} (h : RightProtected s) (hl : LanguageClean s)
    (hg : s.gap=0 ∨ s.gap=3) (hbad : ¬ DangerousReset s)
    (hblank : s.gap=0 → s.right=[]) :
    RightProtected (resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right) := by
  let a := s.left.headD 0
  let b := s.left.tail.headD 0
  let L := s.left.tail.tail
  have h00 : No00 L := no00_tail hl.1
  have hr := protected_tail h (by rcases hg with hg|hg <;> simp [hg])
  have hguard : ∀ n R, s.right=n::R → SmallEven (n+3) → R≠[] → a≠0 →
      b=1 ∨ (b=0 ∧ a%2=1) := by
    intro n R he hn hR ha
    have hg3 : s.gap=3 := by
      rcases hg with hg|hg
      · have hh := hblank hg; rw [he] at hh; contradiction
      · exact hg
    have hn35 : n=3 ∨ n=5 := by unfold SmallEven at hn; omega
    by_cases hb : b=1
    · exact Or.inl hb
    · right
      have hh : ¬ (b≠0 ∨ a%2=0) := by
        intro ht
        exact hbad ⟨hg3,by simpa only [he,List.headD_cons] using hn35,by simpa only [he,List.tail_cons] using hR,ha,hb,ht⟩
      exact ⟨by omega,by omega⟩
  change RightProtected (resetOut a b L s.right)
  cases he : s.right with
  | nil =>
    by_cases ha : a=0
    · simp only [resetOut,ha,ite_true]
      exact protected_simple _ _ _ (by trivial) (by intro hg; omega)
    · simp only [resetOut,ha,ite_false]
      exact protected_simple _ _ _ ⟨by simp,by trivial⟩ (fun _ _ _ => h00)
  | cons n R =>
    have hR : NoInnerEven R := by simpa only [he,List.tail_cons] using hr
    by_cases ha : a=0
    · simp only [resetOut,ha,ite_true]
      exact protected_simple _ _ _ hR (by intro hg; omega)
    · simp only [resetOut,ha,ite_false]
      refine ⟨hR,?_,fun _ _ _ => h00⟩
      intro hn ht
      rcases hguard n R he hn ht ha with hb|⟨hb,ho⟩
      · exact Or.inl (by change b+1=2; omega)
      · exact Or.inr ⟨by change b+1=1; omega,ho⟩

theorem protected_sweep (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (h : RightProtected ⟨a::L,1,n::R⟩) (he : sweep1 a L n R=some (t,s)) : RightProtected s := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · rename_i hn
      obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s
      have hr : NoInnerEven R := protected_tail h (by change ¬ (1=2 ∨ (1=1 ∧ n%2=1)); omega)
      refine protected_simple _ _ _ (inner_even_tail hr) ?_
      intro _ hb ht
      exact False.elim (inner_even_front hr ht hb)
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        exact protected_simple _ _ _ (by trivial) (by simp)
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        have hr : NoInnerEven R' := h.deep
        refine protected_simple _ _ _ (inner_even_tail hr) ?_
        cases R' <;> simp

theorem protected_pad (L : List Nat) (g : Nat) (R : List Nat) (h : RightProtected ⟨L,g,R⟩) :
    RightProtected ⟨L.headD 0::L.tail,g,R⟩ := by
  exact ⟨h.deep,h.second,fun hg hn hr => pad_head_no00 L (h.first hg hn hr)⟩

theorem protected_step {s s' : Section} {t : Nat} (h : RightProtected s) (hl : LanguageClean s)
    (hbad : ¬ DangerousReset s) (he : wholeStep s=some (t,s')) : RightProtected s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact protected_reset h hl (Or.inl rfl) hbad (fun _ => rfl)
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact protected_reset h hl (Or.inr rfl) hbad (by simp)
  · exact protected_sweep _ _ _ _ (protected_pad _ _ _ h) he
  · rename_i n R'
    split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'
      refine protected_simple _ _ _ h.deep ?_
      cases R' <;> simp
  · contradiction

theorem protected_initial : RightProtected initialSection := by
  exact protected_simple _ _ _ (by trivial) (by simp)

theorem protected_no_bad {s : Section} (h : RightProtected s) : ¬ BadContinuation s := by
  intro hb
  have hh := h.first hb.1 hb.2.1 hb.2.2.1
  have hz := block_zero_digits _ hb.2.2.2.2
  exact no00_no001 _ hh ⟨hb.2.2.2.1,hz.1,hz.2⟩

#print axioms protected_step
#print axioms protected_no_bad
end BB6Coverage.Agent47H081
