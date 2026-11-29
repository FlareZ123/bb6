import H081Language

namespace BB6Coverage.Agent47H081

/-- The sole remaining reset predecessor of a first 201 occurrence. -/
def Reset11101 (s : Section) : Prop := (s.gap=0 ∨ s.gap=3) ∧
  s.left.headD 0=1 ∧ s.left.tail.headD 0=1 ∧ s.left.tail.tail.headD 0=1 ∧
  s.left.tail.tail.tail.headD 0=0 ∧ s.left.tail.tail.tail.tail.headD 0=1

theorem lang_resetThreat {s : Section} (h : LanguageClean s) (hr : ResetThreat s) : Reset11101 s := by
  rcases hr with ⟨hg,h1|h2⟩
  · exact ⟨hg,h1⟩
  · have hh : No00 s.left.tail.tail := no00_tail h.1
    exact False.elim (no00_no001 _ hh ⟨h2.2.2.1,h2.2.2.2.1,h2.2.2.2.2⟩)

theorem lang_no201_tail {L : List Nat} (h : ¬ Has201 L) : ¬ Has201 L.tail := by
  cases L with
  | nil => exact h
  | cons a L => exact fun ht => h (Or.inr ht)

theorem lang_no201_cons {a : Nat} {L : List Nat} (h : ¬ Has201 L)
    (hp : ¬ Prefix201 (a::L)) : ¬ Has201 (a::L) := by
  intro hx
  exact hx.elim hp h

theorem lang_no201_pos {a : Nat} {L : List Nat} (h : ¬ Has201 L) (ha : a≠2) :
    ¬ Has201 (a::L) :=
  lang_no201_cons h (fun hp => ha hp.1)

theorem lang_increment_no201 (a : Nat) (L : List Nat) (h : ¬ Has201 L)
    (hp : ¬ Prefix101 (a::L)) : ¬ Has201 ((a+1)::L) := by
  apply lang_no201_cons h
  intro hx
  have ha : a=1 := by have hh := hx.1; change a+1=2 at hh; omega
  exact hp ⟨ha,hx.2.1,hx.2.2⟩

theorem lang_no201_ones (k a : Nat) (L : List Nat) (h : ¬ Has201 L)
    (hp : ¬ Prefix101 (a::L)) : ¬ Has201 (List.replicate k 1 ++ (a+1)::L) := by
  induction k with
  | zero => exact lang_increment_no201 a L h hp
  | succ k ih => exact lang_no201_pos ih (by decide)

theorem lang_sweep_no201 (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (h : ¬ Has201 L) (hp : ¬ Prefix101 (a::L))
    (he : sweep1 a L n R=some (t,s)) : ¬ Has201 s.left := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s
      exact lang_no201_pos (lang_no201_pos (lang_no201_ones _ _ _ h hp) (by decide)) (by decide)
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        exact lang_no201_pos (lang_no201_pos (lang_no201_ones _ _ _ h hp) (by decide)) (by decide)
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        apply lang_no201_cons (lang_no201_ones _ _ _ h hp)
        intro hbad
        exact pos_ones (n/2) a L hbad.2.1

theorem lang_reset_no201 (a b : Nat) (L R : List Nat) (h : ¬ Has201 L) :
    ¬ Has201 (resetOut a b L R).left := by
  cases R <;> by_cases ha : a=0 <;> simp only [resetOut,ha,ite_true,ite_false] <;> exact h

theorem lang_pad_no101 (L : List Nat) (h : ¬ Prefix101 L) : ¬ Prefix101 (L.headD 0::L.tail) := by
  cases L with
  | nil => simp [Prefix101]
  | cons a L => exact h

theorem lang_no201_step {s s' : Section} {t : Nat} (h : LanguageClean s)
    (h201 : ¬ Has201 s.left) (h2 : ¬ TwoThreat s)
    (he : wholeStep s=some (t,s')) : ¬ Has201 s'.left := by
  rcases s with ⟨L,g,R⟩
  have ht := lang_no201_tail h201
  have hp : PhaseClean ⟨L,g,R⟩ := h.2.2
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    exact lang_reset_no201 _ _ _ _ (lang_no201_tail ht)
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    exact lang_reset_no201 _ _ _ _ (lang_no201_tail ht)
  · exact lang_sweep_no201 _ _ _ _ ht (lang_pad_no101 _ (hp rfl).1) he
  · rename_i n R'
    split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'
      apply lang_no201_cons ht
      intro hb
      exact h2 ⟨rfl,hb⟩
  · contradiction

def First201Clean (s : Section) : Prop :=
  LanguageClean s ∧ (¬ Has201 s.left) ∧ (¬ TwoThreat s)

theorem first201_initial : First201Clean initialSection := by
  refine ⟨language_initial,?_,?_⟩
  · simp [Has201,Prefix201,initialSection]
  · simp [TwoThreat,initialSection]

/-- The new invariant is closed provided the input does not have the single
    reset prefix 11101. In particular 21001 and phase-one 101 need no
    independent reachability assumptions. -/
theorem first201_step {s s' : Section} {t : Nat} (h : First201Clean s)
    (hr : RightGood s.right) (h11101 : ¬ Reset11101 s)
    (he : wholeStep s=some (t,s')) : First201Clean s' := by
  exact ⟨language_step h.1 hr he,lang_no201_step h.1 h.2.1 h.2.2 he,
    fun h2 => h11101 (lang_resetThreat h.1 (twoThreat_predecessor he h2))⟩

theorem first201_no_prefix {s : Section} (h : First201Clean s) : ¬ Prefix201 s.left := by
  cases hl : s.left with
  | nil => simp [Prefix201]
  | cons a L =>
    intro hp
    have hh := h.2.1
    rw [hl] at hh
    exact hh (Or.inl (hl ▸ hp))

#print axioms lang_resetThreat
#print axioms lang_no201_step
#print axioms first201_step
#print axioms first201_no_prefix
end BB6Coverage.Agent47H081
