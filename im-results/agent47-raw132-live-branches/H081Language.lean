import H081Interior

namespace BB6Coverage.Agent47H081

/-- Two successive zero digits can occur only in an all-zero suffix.
    The auxiliary invariant applies this to the *tail* of the left stack,
    allowing the two leading zero digits emitted by an even sweep. -/
def No00 : List Nat → Prop
  | [] => True
  | a::L => No00 L ∧ (a=0 → L.headD 0=0 → ∀ x ∈ L, x=0)

def Prefix101 (L : List Nat) : Prop :=
  L.headD 0=1 ∧ L.tail.headD 0=0 ∧ L.tail.tail.headD 0=1

/-- Forbid the pattern 0101 at every position, including implicit padding.
    Its terminal one means padding cannot create a new occurrence. -/
def No0101 : List Nat → Prop
  | [] => True
  | a::L => No0101 L ∧ (a=0 → ¬ Prefix101 L)

theorem no00_tail {L : List Nat} (h : No00 L) : No00 L.tail := by
  cases L with
  | nil => trivial
  | cons a L => exact h.1

theorem no00_pos {L : List Nat} (h : No00 L) {a : Nat} (ha : a≠0) : No00 (a::L) :=
  ⟨h,fun h0 => False.elim (ha h0)⟩

theorem no00_zero_pos {L : List Nat} (h : No00 L) (hp : L.headD 0≠0) : No00 (0::L) :=
  ⟨h,fun _ hz => False.elim (hp hz)⟩

theorem no00_ones (k a : Nat) (L : List Nat) (h : No00 L) :
    No00 (List.replicate k 1 ++ (a+1)::L) := by
  induction k with
  | zero => exact no00_pos h (by omega)
  | succ k ih => exact no00_pos ih (by decide)

theorem pos_ones (k a : Nat) (L : List Nat) :
    (List.replicate k 1 ++ (a+1)::L).headD 0≠0 := by
  cases k <;> simp [List.replicate_succ]

theorem no00_no001 (L : List Nat) (h : No00 L) :
    ¬ (L.headD 0=0 ∧ L.tail.headD 0=0 ∧ L.tail.tail.headD 0=1) := by
  cases L with
  | nil => simp
  | cons a L =>
    cases L with
    | nil => simp
    | cons b L =>
      cases L with
      | nil => simp
      | cons c L =>
        intro ⟨ha,hb,hc⟩
        have hz := h.2 ha hb c (by simp)
        change c=1 at hc
        omega

theorem no0101_tail {L : List Nat} (h : No0101 L) : No0101 L.tail := by
  cases L with
  | nil => trivial
  | cons a L => exact h.1

theorem no0101_pos {L : List Nat} (h : No0101 L) {a : Nat} (ha : a≠0) : No0101 (a::L) :=
  ⟨h,fun h0 => False.elim (ha h0)⟩

theorem no0101_zero {L : List Nat} (h : No0101 L) (hp : ¬ Prefix101 L) : No0101 (0::L) :=
  ⟨h,fun _ => hp⟩

theorem no0101_ones (k a : Nat) (L : List Nat) (h : No0101 L) :
    No0101 (List.replicate k 1 ++ (a+1)::L) := by
  induction k with
  | zero => exact no0101_pos h (by omega)
  | succ k ih => exact no0101_pos ih (by decide)

theorem ones_no101_of_pos (k a : Nat) (L : List Nat) (hk : k>0) :
    ¬ Prefix101 (List.replicate k 1 ++ (a+1)::L) := by
  cases k with
  | zero => omega
  | succ k =>
    intro h
    have hz : (List.replicate k 1 ++ (a+1)::L).headD 0=0 := h.2.1
    exact pos_ones k a L hz

theorem increment_no101 (a : Nat) (L : List Nat) (h : No00 (a::L)) :
    ¬ Prefix101 ((a+1)::L) := by
  intro hp
  have ha : a=0 := by have := hp.1; simp at this; omega
  exact no00_no001 (a::L) h ⟨ha,hp.2.1,hp.2.2⟩

/-- Extra phase-one obligations. The right value 2 cannot follow an even
    sweep, because every deeper run of a RightGood stack is at least 3. -/
def PhaseClean (s : Section) : Prop := s.gap=1 →
    (¬ Prefix101 s.left) ∧ (s.right.headD 0=2 → No00 s.left)

def LanguageClean (s : Section) : Prop :=
    No00 s.left.tail ∧ No0101 s.left ∧ PhaseClean s

theorem reset_language (a b : Nat) (L R : List Nat)
    (h00 : No00 (b::L)) (h01 : No0101 (b::L)) : LanguageClean (resetOut a b L R) := by
  have hl := no00_tail h00
  have hq := no0101_tail h01
  change No00 L at hl
  change No0101 L at hq
  have hp : b=0 → ¬ Prefix101 L := fun hb => h01.2 hb
  cases R <;> by_cases ha : a=0 <;> simp only [resetOut,ha,ite_true,ite_false,LanguageClean,PhaseClean]
  all_goals refine ⟨no00_tail hl,hq,?_⟩
  all_goals intro hg; try omega
  all_goals exact ⟨hp (by omega),fun _ => hl⟩

/-- With a left stack possibly shorter than two digits, the padding can
    create only zeros and no forbidden positive-ending pattern. -/
theorem pad_head_no00 (L : List Nat) (h : No00 L) : No00 (L.headD 0::L.tail) := by
  cases L with
  | nil => simp [No00]
  | cons a L => exact h

theorem pad_head_no0101 (L : List Nat) (h : No0101 L) : No0101 (L.headD 0::L.tail) := by
  cases L <;> simp_all [No0101,Prefix101]

theorem sweep_language (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (h00 : No00 L) (h01 : No0101 (a::L))
    (h2 : n=2 → No00 (a::L)) (hr : RightGood (n::R))
    (he : sweep1 a L n R=some (t,s)) : LanguageClean s := by
  have htail := no0101_tail h01
  change No0101 L at htail
  unfold sweep1 at he
  split at he
  · contradiction
  · rename_i hn
    split at he
    · rename_i heven
      obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s
      let k := n/2-1
      let W := List.replicate k 1 ++ (a+1)::L
      have hW00 : No00 W := no00_ones k a L h00
      have hW01 : No0101 W := no0101_ones k a L htail
      have hWpos : W.headD 0≠0 := pos_ones k a L
      have hWnot : ¬ Prefix101 W := by
        by_cases hk : k>0
        · exact ones_no101_of_pos k a L hk
        · have hk0 : k=0 := by omega
          have hn2 : n=2 := by dsimp [k] at hk0; omega
          have hi := increment_no101 a L (h2 hn2)
          simpa [W,hk0] using hi
      change No00 (0::W) ∧ No0101 (0::0::W) ∧ PhaseClean (mkGap (0::0::W) 1 R)
      refine ⟨no00_zero_pos hW00 hWpos,no0101_zero (no0101_zero hW01 hWnot) (by simp [Prefix101]),?_⟩
      intro hg
      refine ⟨by simp [Prefix101,mkGap],?_⟩
      intro hr2
      cases R with
      | nil => simp [mkGap] at hr2
      | cons m R =>
        have hm : 3≤m := by cases hr with | cons _ _ _ _ h _ => exact h
        change m=2 at hr2
        omega
    · rename_i hodd
      split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        have h3 : n≥3 := by cases hr with | one _ hp hm => omega
        let W := List.replicate (n/2) 1 ++ (a+1)::L
        have hW00 : No00 W := no00_ones _ _ _ h00
        have hW01 : No0101 W := no0101_ones _ _ _ htail
        change No00 (0::W) ∧ No0101 (1::0::W) ∧ PhaseClean ⟨1::0::W,0,[]⟩
        exact ⟨no00_zero_pos hW00 (pos_ones _ _ _),no0101_pos (no0101_zero hW01 (ones_no101_of_pos _ _ _ (by omega))) (by decide),by simp [PhaseClean]⟩
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        have hm : 3≤m+1 := by cases hr with | cons _ _ _ _ h _ => exact h
        let W := List.replicate (n/2) 1 ++ (a+1)::L
        change No00 W ∧ No0101 (m::W) ∧ PhaseClean (mkGap (m::W) 3 R')
        refine ⟨no00_ones _ _ _ h00,no0101_pos (no0101_ones _ _ _ htail) (by omega),?_⟩
        cases R' <;> simp [PhaseClean,mkGap]

theorem language_initial : LanguageClean initialSection := by
  simp [LanguageClean,No00,No0101,PhaseClean,initialSection]

/-- All three language conditions are preserved without assuming that
    the dangerous reset prefix 11101 is absent. -/
theorem language_step {s s' : Section} {t : Nat}
    (h : LanguageClean s) (hr : RightGood s.right)
    (he : wholeStep s=some (t,s')) : LanguageClean s' := by
  rcases s with ⟨L,g,R⟩
  have h00 : No00 L.tail := h.1
  have h01 : No0101 L := h.2.1
  have hp : PhaseClean ⟨L,g,R⟩ := h.2.2
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    exact reset_language _ _ _ _ (pad_head_no00 _ h00) (pad_head_no0101 _ (no0101_tail h01))
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    exact reset_language _ _ _ _ (pad_head_no00 _ h00) (pad_head_no0101 _ (no0101_tail h01))
  · rename_i n R'
    have hp' := hp rfl
    exact sweep_language _ _ _ _ h00 (pad_head_no0101 _ h01) (fun hn => pad_head_no00 _ (hp'.2 hn)) hr he
  · rename_i n R'
    split at he
    · contradiction
    · rename_i hn
      obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'
      refine ⟨h00,no0101_pos (no0101_tail h01) (by omega),?_⟩
      cases R' <;> simp [PhaseClean,mkGap]
  · contradiction

#print axioms language_initial
#print axioms language_step
end BB6Coverage.Agent47H081
