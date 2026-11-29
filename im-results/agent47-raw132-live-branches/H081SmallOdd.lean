import H081RightProtection

namespace BB6Coverage.Agent47H081

def SafePair (a b : Nat) : Prop := a=0 ∨ b=1 ∨ (b=0 ∧ a%2=1)

theorem safe_pair_small (a b : Nat) (ha : a≤1) (hb : b≤1) : SafePair a b := by
  unfold SafePair; omega

def NoReset01 (s : Section) : Prop := (s.gap=0 ∨ s.gap=3) → s.left.headD 0=0 → s.left.tail.headD 0≠1

theorem no_reset01_reset {s : Section} (h : First201Clean s) :
    NoReset01 (resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right) := by
  cases hr : s.right <;> by_cases ha : s.left.headD 0=0 <;> simp only [NoReset01,resetOut,ha,ite_true,ite_false]
  all_goals intro hg hc hd
  all_goals rcases hg with hg|hg; try omega
  all_goals first
    | have hb : s.left.tail.headD 0=1 := by omega
      have hn := pad_head_no0101 _ h.1.2.1
      exact hn.2 ha ⟨hb,hc,hd⟩
    | have hb : s.left.tail.headD 0=2 := by omega
      have hh := lang_no201_tail h.2.1
      cases hL : s.left.tail with
      | nil => simp [hL] at hb
      | cons b L =>
        rw [hL] at hh
        apply hh
        left
        exact ⟨by simpa only [hL,List.headD_cons] using hb,by simpa only [hL,List.tail_cons] using hc,by simpa only [hL,List.tail_cons] using hd⟩

theorem no_reset01_sweep (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (hr : RightGood (n::R)) (he : sweep1 a L n R=some (t,s)) : NoReset01 s := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s; simp [NoReset01,mkGap]
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; simp [NoReset01]
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        have hm : 3≤m+1 := by cases hr with | cons _ _ _ _ h _ => exact h
        intro _ hh; simp [mkGap] at hh; omega

theorem no_reset01_step {s s' : Section} {t : Nat} (h : First201Clean s)
    (hr : RightGood s.right) (he : wholeStep s=some (t,s')) : NoReset01 s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact no_reset01_reset h
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact no_reset01_reset h
  · exact no_reset01_sweep _ _ _ _ hr he
  · split at he
    · contradiction
    · rename_i hn
      obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; intro _ hh; simp [mkGap] at hh; omega
  · contradiction

/-- Only the four digits after each nonleading 2 matter for small-right
    reset safety. The condition includes implicit terminal zeros. -/
def AfterTwo (L : List Nat) : Prop := L.headD 0≠2 ∧ L.tail.headD 0≠2 ∧
  L.tail.tail.headD 0≠2 ∧ L.tail.tail.tail.headD 0≠2 ∧
  ¬ (L.headD 0=1 ∧ L.tail.headD 0=1 ∧ L.tail.tail.headD 0=1 ∧ L.tail.tail.tail.headD 0=0)

def SpacedTwo : List Nat → Prop
  | [] => True
  | a::L => SpacedTwo L ∧ (a=2 → AfterTwo L)

def Spacing2 (s : Section) : Prop := SpacedTwo s.left.tail

theorem spaced_pad (L : List Nat) (h : SpacedTwo L) : SpacedTwo (L.headD 0::L.tail) := by
  cases L with
  | nil => simp [SpacedTwo]
  | cons a L => exact h

theorem low_head {L : List Nat} (h : ∀ x ∈ L, x≤2) : L.headD 0≤2 := by
  cases L with
  | nil => decide
  | cons a L => exact h a (by simp)

theorem low_tail {L : List Nat} (h : ∀ x ∈ L, x≤2) : ∀ x ∈ L.tail, x≤2 := by
  cases L with
  | nil => simp
  | cons a L => intro x hx; exact h x (List.mem_cons_of_mem _ hx)

def Top2Good (s : Section) : Prop := s.gap=3 → s.right.headD 0=2 →
  s.left.tail.headD 0≠2 ∧
  (s.left.tail.headD 0=1 → SafePair (s.left.headD 0+s.left.tail.tail.headD 0) (s.left.tail.tail.tail.headD 0))

theorem afterTwo_top2 (L R : List Nat) (h : AfterTwo L) (hl : ∀ x ∈ L, x≤2)
    (h201 : ¬ (L.headD 0=0 ∧ L.tail.headD 0=1)) : Top2Good ⟨L,3,2::R⟩ := by
  have ha := low_head hl
  have hb := low_head (low_tail hl)
  have hc := low_head (low_tail (low_tail hl))
  have hd := low_head (low_tail (low_tail (low_tail hl)))
  intro _ _
  refine ⟨h.2.1,?_⟩
  intro hb1
  change L.tail.headD 0=1 at hb1
  change SafePair (L.headD 0+L.tail.tail.headD 0) (L.tail.tail.tail.headD 0)
  unfold SafePair
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  have ha1 : L.headD 0=1 := by omega
  simp only at *
  omega

def Top35Good (s : Section) : Prop := s.gap=3 → (s.right.headD 0=3 ∨ s.right.headD 0=5) →
  s.right.tail≠[] → SafePair (s.left.headD 0) (s.left.tail.headD 0)

theorem top35_no_danger {s : Section} (h : Top35Good s) : ¬ DangerousReset s := by
  intro hb
  rcases h hb.1 hb.2.1 hb.2.2.1 with h0|h1|⟨h0,hodd⟩
  · exact hb.2.2.2.1 h0
  · exact hb.2.2.2.2.1 h1
  · rcases hb.2.2.2.2.2 with hn|he
    · exact hn h0
    · omega

def NoInnerValue (v : Nat) : List Nat → Prop
  | [] => True
  | n::R => (R≠[] → n≠v) ∧ NoInnerValue v R

theorem inner_value_tail {v : Nat} {R : List Nat} (h : NoInnerValue v R) : NoInnerValue v R.tail := by
  cases R with
  | nil => trivial
  | cons n R => exact h.2

theorem inner_value_front {v : Nat} {R : List Nat} (h : NoInnerValue v R) (ht : R.tail≠[]) : R.headD 0≠v := by
  cases R with
  | nil => exact False.elim (ht rfl)
  | cons n R => exact h.1 ht

theorem spaced_tail {L : List Nat} (h : SpacedTwo L) : SpacedTwo L.tail := by
  cases L with
  | nil => trivial
  | cons a L => exact h.1

theorem spaced_after {L : List Nat} (h : SpacedTwo L) (ha : L.headD 0=2) : AfterTwo L.tail := by
  cases L with
  | nil => simp at ha
  | cons a L => exact h.2 ha

theorem no201_after_two {L : List Nat} (h : ¬ Has201 L) (ha : L.headD 0=2) :
    ¬ (L.tail.headD 0=0 ∧ L.tail.tail.headD 0=1) := by
  cases L with
  | nil => simp at ha
  | cons a L => intro hh; exact h (Or.inl ⟨ha,hh.1,hh.2⟩)

/-- Nonbottom 3 never appears below the top. A nonbottom 5 is at most
    second; if second, the next operation must remove the run above it.
    A phase-two exposure of 5 carries the exact required left guard. -/
structure LowRight (s : Section) : Prop where
  no3 : NoInnerValue 3 s.right.tail
  deep5 : NoInnerValue 5 s.right.tail.tail
  second5 : s.right.tail.headD 0=5 → s.right.tail.tail≠[] → s.gap=1 ∨ s.gap=2
  transfer5 : s.gap=2 → s.right.tail.headD 0=5 → s.right.tail.tail≠[] →
    SafePair (s.left.headD 0+s.right.headD 0) (s.left.tail.headD 0)
  top2 : Top2Good s
  top35 : Top35Good s

theorem lowright_tail5 {s : Section} (h : LowRight s) (hg : s.gap≠1 ∧ s.gap≠2) : NoInnerValue 5 s.right.tail := by
  cases hr : s.right.tail with
  | nil => trivial
  | cons n R =>
    refine ⟨fun hR hn => ?_,?_⟩
    rcases h.second5 (by simpa only [hr,List.headD_cons] using hn) (by simpa only [hr,List.tail_cons] using hR) with he|he
    · exact hg.1 he
    · exact hg.2 he
    simpa only [hr,List.tail_cons] using h.deep5

theorem lowright_simple (L : List Nat) (g : Nat) (R : List Nat)
    (h3 : NoInnerValue 3 R.tail) (h5 : NoInnerValue 5 R.tail)
    (h2 : Top2Good ⟨L,g,R⟩) (h35 : Top35Good ⟨L,g,R⟩) : LowRight ⟨L,g,R⟩ := by
  refine ⟨h3,inner_value_tail h5,?_,?_,h2,h35⟩
  · intro hn ht; exact False.elim (inner_value_front h5 ht hn)
  · intro _ hn ht; exact False.elim (inner_value_front h5 ht hn)

theorem rightgood_head_pos {n : Nat} {R : List Nat} (h : RightGood (n::R)) : 0<n := by
  cases h <;> omega

theorem rightgood_next {n m : Nat} {R : List Nat} (h : RightGood (n::m::R)) : 3≤m := by
  cases h with | cons _ _ _ _ hm _ => exact hm

theorem rightgood_tail_low {n : Nat} {R : List Nat} (h : RightGood (n::R)) : RightGood R := by
  cases h with
  | one => exact .nil
  | cons _ _ _ _ _ h => exact h

theorem lowright_reset_top {s : Section} (hspace : Spacing2 s) (h201 : First201Clean s)
    (hl : ∀ x ∈ s.left.tail, x≤2) (h01 : NoReset01 s) (hg : s.gap=0 ∨ s.gap=3)
    (rs : List Nat) (hrs : rs.headD 0≠2) :
    Top2Good (if s.left.headD 0=0 then ⟨s.left.tail.tail,s.left.tail.headD 0+2,rs⟩ else
      ⟨s.left.tail.tail,s.left.tail.headD 0+1,s.left.headD 0::rs⟩) ∧
    Top35Good (if s.left.headD 0=0 then ⟨s.left.tail.tail,s.left.tail.headD 0+2,rs⟩ else
      ⟨s.left.tail.tail,s.left.tail.headD 0+1,s.left.headD 0::rs⟩) := by
  let a := s.left.headD 0
  let b := s.left.tail.headD 0
  let L := s.left.tail.tail
  have hlow : ∀ x ∈ L, x≤2 := low_tail hl
  have hafter : b=2 → AfterTwo L := fun hb => spaced_after hspace hb
  have hn201 : b=2 → ¬ (L.headD 0=0 ∧ L.tail.headD 0=1) :=
    fun hb => no201_after_two (lang_no201_tail h201.2.1) hb
  change Top2Good (if a=0 then ⟨L,b+2,rs⟩ else ⟨L,b+1,a::rs⟩) ∧
    Top35Good (if a=0 then ⟨L,b+2,rs⟩ else ⟨L,b+1,a::rs⟩)
  by_cases ha : a=0
  · simp only [ha,ite_true,Top2Good,Top35Good]
    have hb : b≠1 := h01 hg ha
    exact ⟨fun he _ => by omega,fun he _ _ => by omega⟩
  · simp only [ha,ite_false]
    constructor
    · intro he ht
      change b+1=3 at he
      change a=2 at ht
      have hb : b=2 := by omega
      exact afterTwo_top2 L rs (hafter hb) hlow (hn201 hb) rfl rfl
    · intro he _ _
      change b+1=3 at he
      have hb : b=2 := by omega
      obtain ⟨hh1,hh2,_,_,_⟩ := hafter hb
      change SafePair (L.headD 0) (L.tail.headD 0)
      exact safe_pair_small _ _ (by have := low_head hlow; omega) (by have := low_head (low_tail hlow); omega)

theorem lowright_reset {s : Section} (h : LowRight s) (hspace : Spacing2 s) (h201 : First201Clean s)
    (hl : ∀ x ∈ s.left.tail, x≤2) (h01 : NoReset01 s) (hr : RightGood s.right)
    (hg : s.gap=0 ∨ s.gap=3) (hblank : s.gap=0 → s.right=[]) :
    LowRight (resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right) := by
  let a := s.left.headD 0
  let b := s.left.tail.headD 0
  let L := s.left.tail.tail
  have h5 := lowright_tail5 h (by rcases hg with hg|hg <;> simp [hg])
  have hb : b≤2 := low_head hl
  change LowRight (resetOut a b L s.right)
  cases he : s.right with
  | nil =>
    have ht := lowright_reset_top hspace h201 hl h01 hg [3] (by decide)
    by_cases ha : a=0
    · simp only [resetOut,ha,ite_true]
      exact lowright_simple _ _ _ trivial trivial (by simpa only [show s.left.headD 0=0 from ha,ite_true] using ht.1) (by simpa only [show s.left.headD 0=0 from ha,ite_true] using ht.2)
    · simp only [resetOut,ha,ite_false]
      exact lowright_simple _ _ _ (by simp [NoInnerValue]) (by simp [NoInnerValue])
        (by simpa only [show s.left.headD 0≠0 from ha,ite_false] using ht.1) (by simpa only [show s.left.headD 0≠0 from ha,ite_false] using ht.2)
  | cons n R =>
    have h3 : NoInnerValue 3 R := by simpa only [he,List.tail_cons] using h.no3
    have h5 : NoInnerValue 5 R := by simpa only [he,List.tail_cons] using h5
    have hn : 0<n := rightgood_head_pos (he ▸ hr)
    have ht := lowright_reset_top hspace h201 hl h01 hg ((n+3)::R) (by simp)
    have hg3 : s.gap=3 := by
      rcases hg with hg|hg
      · have hh := hblank hg; rw [he] at hh; contradiction
      · exact hg
    by_cases ha : a=0
    · simp only [resetOut,ha,ite_true]
      exact lowright_simple _ _ _ h3 h5 (by simpa only [show s.left.headD 0=0 from ha,ite_true] using ht.1) (by simpa only [show s.left.headD 0=0 from ha,ite_true] using ht.2)
    · simp only [resetOut,ha,ite_false]
      refine ⟨⟨fun _ => by omega,h3⟩,h5,?_,?_,by simpa only [show s.left.headD 0≠0 from ha,ite_false] using ht.1,by simpa only [show s.left.headD 0≠0 from ha,ite_false] using ht.2⟩
      · intro h5n _
        change n+3=5 at h5n
        have hn2 : n=2 := by omega
        have hh := h.top2 hg3 (by simpa only [he,List.headD_cons] using hn2)
        change b+1=1 ∨ b+1=2
        have hh1 : b≠2 := hh.1
        omega
      · intro hgap h5n _
        change n+3=5 at h5n
        change b+1=2 at hgap
        have hn2 : n=2 := by omega
        have hh := h.top2 hg3 (by simpa only [he,List.headD_cons] using hn2)
        change SafePair (L.headD 0+a) (L.tail.headD 0)
        rw [Nat.add_comm]
        exact hh.2 (by change b=1; omega)

theorem lowright_sweep (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (h : LowRight ⟨a::L,1,n::R⟩) (hr : RightGood (n::R))
    (he : sweep1 a L n R=some (t,s)) : LowRight s := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s
      exact lowright_simple _ _ _ (inner_value_tail h.no3) h.deep5
        (by cases R <;> simp [Top2Good,mkGap]) (by cases R <;> simp [Top35Good,mkGap])
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        exact lowright_simple _ _ _ trivial trivial (by simp [Top2Good]) (by simp [Top35Good])
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        have h3 : NoInnerValue 3 R' := inner_value_tail h.no3
        have h5 : NoInnerValue 5 R' := h.deep5
        have hrg := rightgood_tail_low hr
        refine lowright_simple _ _ _ (inner_value_tail h3) (inner_value_tail h5) ?_ ?_
        · cases R' with
          | nil => simp [Top2Good,mkGap]
          | cons r T =>
            have hg := rightgood_next hrg
            intro _ he
            change r=2 at he
            omega
        · intro _ hval ht
          change R'.headD 0=3 ∨ R'.headD 0=5 at hval
          change R'.tail≠[] at ht
          exact False.elim (hval.elim (inner_value_front h3 ht) (inner_value_front h5 ht))

theorem lowright_transfer (L R : List Nat) (n : Nat)
    (h : LowRight ⟨L,2,n::R⟩) (hr : RightGood (n::R)) :
    LowRight (mkGap ((L.headD 0+n)::L.tail) 3 R) := by
  have h3 : NoInnerValue 3 R := h.no3
  have h5 : NoInnerValue 5 R.tail := h.deep5
  refine lowright_simple _ _ _ (inner_value_tail h3) h5 ?_ ?_
  · cases R with
    | nil => simp [Top2Good,mkGap]
    | cons r T =>
      have hg := rightgood_next hr
      intro _ he
      change r=2 at he
      omega
  · intro _ hval ht
    change R.headD 0=3 ∨ R.headD 0=5 at hval
    change R.tail≠[] at ht
    rcases hval with hval|hval
    · exact False.elim (inner_value_front h3 ht hval)
    · exact h.transfer5 rfl hval ht

theorem lowright_pad (L R : List Nat) (g : Nat) (h : LowRight ⟨L,g,R⟩) :
    LowRight ⟨L.headD 0::L.tail,g,R⟩ := by
  cases L with
  | nil =>
    refine ⟨h.no3,h.deep5,h.second5,?_,?_,?_⟩
    · exact h.transfer5
    · exact h.top2
    · exact h.top35
  | cons a L => exact h

theorem lowright_step {s s' : Section} {t : Nat} (h : LowRight s) (hspace : Spacing2 s)
    (h201 : First201Clean s) (hl : ∀ x ∈ s.left.tail, x≤2) (h01 : NoReset01 s)
    (hr : RightGood s.right) (he : wholeStep s=some (t,s')) : LowRight s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact lowright_reset h hspace h201 hl h01 hr (Or.inl rfl) (fun _ => rfl)
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact lowright_reset h hspace h201 hl h01 hr (Or.inr rfl) (by simp)
  · exact lowright_sweep _ _ _ _ (lowright_pad _ _ _ h) hr he
  · split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; exact lowright_transfer _ _ _ h hr
  · contradiction

theorem lowright_initial : LowRight initialSection := by
  exact lowright_simple _ _ _ trivial trivial (by simp [Top2Good,initialSection]) (by simp [Top35Good,initialSection])


/-- The only operation that creates an interior 2 is a phase-one sweep
    incrementing a leading 1. Thus spacing can be proved by a condition
    on its original left tail, before the sweep. -/
def SpacingThreat (s : Section) : Prop := s.gap=1 ∧ s.left.headD 0=1 ∧ ¬ AfterTwo s.left.tail

theorem spaced_ones (k : Nat) (L : List Nat) (h : SpacedTwo L) :
    SpacedTwo (List.replicate k 1 ++ L) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ⟨ih,by simp⟩

theorem spaced_sweep (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (h : SpacedTwo L) (ht : a=1 → AfterTwo L) (he : sweep1 a L n R=some (t,s)) : Spacing2 s := by
  have hh : SpacedTwo ((a+1)::L) := ⟨h,fun he => ht (by omega)⟩
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s
      exact ⟨spaced_ones _ _ hh,by simp⟩
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        exact ⟨spaced_ones _ _ hh,by simp⟩
      · contradiction
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        exact spaced_ones _ _ hh

theorem spacing_step {s s' : Section} {t : Nat} (h : Spacing2 s) (ht : ¬ SpacingThreat s)
    (he : wholeStep s=some (t,s')) : Spacing2 s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    simp only [resetOut,Spacing2]
    split <;> exact spaced_tail (spaced_tail h)
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    simp only [resetOut,Spacing2]
    split <;> exact spaced_tail (spaced_tail h)
  · apply spaced_sweep _ _ _ _ h _ he
    intro ha
    exact Classical.byContradiction (fun hbad => ht ⟨rfl,ha,hbad⟩)
  · split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; exact h
  · contradiction

theorem spacing_initial : Spacing2 initialSection := by trivial

theorem no_reset01_initial : NoReset01 initialSection := by simp [NoReset01,initialSection]

#print axioms no_reset01_step
#print axioms lowright_step
#print axioms top35_no_danger
#print axioms spacing_step
end BB6Coverage.Agent47H081
