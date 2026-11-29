import H081First201

namespace BB6Coverage.Agent47H081

/-- A prefix of exactly k ones followed by 0,1. The final 1 makes this
    invariant under the implicit trailing-zero convention. -/
def OneBlock (k : Nat) (L : List Nat) : Prop := (List.replicate k 1 ++ [0,1]) <+: L

def NoMarked (m k : Nat) : List Nat → Prop
  | [] => True
  | a::L => NoMarked m k L ∧ (a=m → ¬ OneBlock k L)

theorem block_nil (k : Nat) : ¬ OneBlock k [] := by
  intro h
  have hh := List.IsPrefix.length_le h
  simp at hh

theorem block_zero (L : List Nat) : OneBlock 0 L ↔ [0,1] <+: L := by rfl

theorem block_succ (k a : Nat) (L : List Nat) :
    OneBlock (k+1) (a::L) ↔ a=1 ∧ OneBlock k L := by
  simp [OneBlock,List.replicate_succ,List.cons_prefix_cons,eq_comm]

theorem block_head (k : Nat) (L : List Nat) (h : OneBlock (k+1) L) : L.headD 0=1 := by
  cases L with
  | nil => exact False.elim (block_nil _ h)
  | cons a L => exact (block_succ _ _ _).mp h |>.1

theorem block_zero_head (L : List Nat) (h : OneBlock 0 L) : L.headD 0=0 := by
  cases L with
  | nil => exact False.elim (block_nil _ h)
  | cons a L =>
    rw [block_zero,List.cons_prefix_cons] at h
    exact h.1.symm

theorem block_zero_digits (L : List Nat) (h : OneBlock 0 L) : L.headD 0=0 ∧ L.tail.headD 0=1 := by
  cases L with
  | nil => exact False.elim (block_nil _ h)
  | cons a L =>
    rw [block_zero,List.cons_prefix_cons] at h
    cases L with
    | nil => have hh := List.IsPrefix.length_le h.2; simp at hh
    | cons b L =>
      rw [List.cons_prefix_cons] at h
      exact ⟨h.1.symm,h.2.1.symm⟩

theorem block_shift (j k a : Nat) (L : List Nat) (hz : a=0 → L.headD 0=0)
    (h : OneBlock k (List.replicate j 1 ++ (a+1)::L)) :
    k=j+1 ∧ a=0 ∧ OneBlock 0 L := by
  induction j generalizing k with
  | zero =>
    simp only [List.replicate_zero,List.nil_append] at h
    cases k with
    | zero => have hh := block_zero_head _ h; simp at hh
    | succ k =>
      have hh := (block_succ _ _ _).mp h
      have ha : a=0 := by omega
      have h0 := hz ha
      cases k with
      | zero => exact ⟨rfl,ha,hh.2⟩
      | succ k => have h1 := block_head _ _ hh.2; omega
  | succ j ih =>
    simp only [List.replicate_succ,List.cons_append] at h
    cases k with
    | zero => have hh := block_zero_head _ h; simp at hh
    | succ k =>
      obtain ⟨hk,ha,hL⟩ := ih k ((block_succ _ _ _).mp h).2
      exact ⟨by omega,ha,hL⟩

theorem marked_tail {m k : Nat} {L : List Nat} (h : NoMarked m k L) : NoMarked m k L.tail := by
  cases L with
  | nil => trivial
  | cons a L => exact h.1

theorem marked_cons {m k a : Nat} {L : List Nat} (h : NoMarked m k L)
    (hp : a=m → ¬ OneBlock k L) : NoMarked m k (a::L) := ⟨h,hp⟩

theorem marked_cons_ne {m k a : Nat} {L : List Nat} (h : NoMarked m k L) (ha : a≠m) :
    NoMarked m k (a::L) := ⟨h,fun e => False.elim (ha e)⟩

theorem marked_ones {m k : Nat} (j : Nat) {L : List Nat} (h : NoMarked m k L) (hm : m≠1) :
    NoMarked m k (List.replicate j 1 ++ L) := by
  induction j with
  | zero => exact h
  | succ j ih => exact marked_cons_ne ih (Ne.symm hm)

theorem marked_pad {m k : Nat} (L : List Nat) (h : NoMarked m k L) :
    NoMarked m k (L.headD 0::L.tail) := by
  cases L with
  | nil => exact ⟨trivial,fun _ => block_nil _⟩
  | cons a L => exact h

theorem block_pad {k : Nat} (L : List Nat) (h : ¬ OneBlock k L) :
    ¬ OneBlock k (L.headD 0::L.tail) := by
  cases L with
  | nil =>
    intro hb
    have hh := List.IsPrefix.length_le hb
    simp at hh
  | cons a L => exact h

theorem no00_zeros {L : List Nat} (h : No00 L) (h0 : L.headD 0=0) (h1 : L.tail.headD 0=0) :
    L.tail.tail.headD 0=0 := by
  cases L with
  | nil => rfl
  | cons a L =>
    cases L with
    | nil => rfl
    | cons b L =>
      cases L with
      | nil => rfl
      | cons c L => exact h.2 h0 h1 c (by simp)

def PhaseZeroPair (s : Section) : Prop := s.gap=1 → s.left.headD 0=0 → s.left.tail.headD 0=0

theorem zeroPair_reset (a b : Nat) (L R : List Nat) (h : No00 (b::L)) :
    PhaseZeroPair (resetOut a b L R) := by
  cases R <;> by_cases ha : a=0 <;> simp only [resetOut,ha,ite_true,ite_false,PhaseZeroPair]
  all_goals intro hg h0; try omega
  all_goals exact no00_zeros h (by simp; omega) h0

theorem zeroPair_sweep (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (he : sweep1 a L n R=some (t,s)) : PhaseZeroPair s := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s; simp [PhaseZeroPair,mkGap]
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; simp [PhaseZeroPair]
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; cases R' <;> simp [PhaseZeroPair,mkGap]

theorem zeroPair_step {s s' : Section} {t : Nat} (h : LanguageClean s)
    (he : wholeStep s=some (t,s')) : PhaseZeroPair s' := by
  rcases s with ⟨L,g,R⟩
  have h00 : No00 L.tail := h.1
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact zeroPair_reset _ _ _ _ (pad_head_no00 _ h00)
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact zeroPair_reset _ _ _ _ (pad_head_no00 _ h00)
  · exact zeroPair_sweep _ _ _ _ he
  · rename_i n R'
    split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; cases R' <;> simp [PhaseZeroPair,mkGap]
  · contradiction

end BB6Coverage.Agent47H081

namespace BB6Coverage.Agent47H081

/-- The only permitted short marked block is at the front of a blank-right
    reset whose first two left digits are both zero. It will be removed
    by the reset itself. -/
def ShortSafe (k : Nat) (s : Section) : Prop := NoMarked 0 k s.left ∨
  (s.gap=0 ∧ s.left.headD 0=0 ∧ s.left.tail.headD 0=0 ∧ NoMarked 0 k s.left.tail.tail)

def PhaseNoShort (k : Nat) (s : Section) : Prop := s.gap=1 → ¬ OneBlock k s.left

/-- The only remaining arithmetic guard for these marked-block invariants. -/
def BadContinuation (s : Section) : Prop := s.gap=1 ∧
  (s.right.headD 0=6 ∨ s.right.headD 0=8) ∧ s.right.tail≠[] ∧
  s.left.headD 0=0 ∧ OneBlock 0 s.left.tail

theorem short_tail2 {k : Nat} {s : Section} (h : ShortSafe k s) : NoMarked 0 k s.left.tail.tail := by
  rcases h with h|h
  · exact marked_tail (marked_tail h)
  · exact h.2.2.2

theorem short_ordinary {k : Nat} {s : Section} (h : ShortSafe k s) (hg : s.gap≠0) : NoMarked 0 k s.left := by
  rcases h with h|h
  · exact h
  · exact False.elim (hg h.1)

theorem short_word (j a k : Nat) (L : List Nat) (h : NoMarked 0 k L) :
    NoMarked 0 k (List.replicate j 1 ++ (a+1)::L) :=
  marked_ones j (marked_cons_ne h (by omega)) (by decide)

theorem short_reset {k : Nat} {s : Section} (h : ShortSafe k s) :
    ShortSafe k (resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right) := by
  left
  have hh := short_tail2 h
  cases hr : s.right <;> by_cases ha : s.left.headD 0=0 <;> simpa only [resetOut,ha,ite_true,ite_false] using hh

theorem short_phase_reset {k : Nat} {s : Section} (h : ShortSafe k s) :
    PhaseNoShort k (resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right) := by
  cases hr : s.right <;> by_cases ha : s.left.headD 0=0 <;> simp only [PhaseNoShort,resetOut,ha,ite_true,ite_false]
  all_goals intro hg hb; try omega
  all_goals
    have hz : s.left.tail.headD 0=0 := by omega
    rcases h with h|h
    · exact (marked_pad s.left.tail (marked_tail h)).2 hz hb
    · exact ha h.2.1

theorem short_sweep (k a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (hk : k=3 ∨ k=4) (h : NoMarked 0 k L) (hz : a=0 → L.headD 0=0)
    (hr : RightGood (n::R))
    (hguard : R≠[] → n=6 ∨ n=8 → a=0 → ¬ OneBlock 0 L)
    (he : sweep1 a L n R=some (t,s)) : ShortSafe k s ∧ PhaseNoShort k s := by
  unfold sweep1 at he
  split at he
  · contradiction
  · rename_i hn
    split at he
    · rename_i heven
      obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s
      let j := n/2-1
      let W := List.replicate j 1 ++ (a+1)::L
      have hW : NoMarked 0 k W := short_word j a k L h
      have hnot0 : ¬ OneBlock k (0::W) := by
        intro hb
        have h1 : 0=1 := by have hhead := block_head (k-1) (0::W) (by rwa [show k-1+1=k by omega]); exact hhead
        omega
      constructor
      · cases R with
        | nil => exact Or.inr ⟨rfl,rfl,rfl,hW⟩
        | cons m R =>
          left
          apply marked_cons _ (fun _ => hnot0)
          apply marked_cons hW
          intro _ hb
          obtain ⟨hkj,ha,hL⟩ := block_shift j k a L hz hb
          have hn68 : n=6 ∨ n=8 := by dsimp [j] at hkj; omega
          exact hguard (by simp) hn68 ha hL
      · intro hg hb
        have hhead := block_head (k-1) (0::0::W) (by rwa [show k-1+1=k by omega] )
        simp at hhead
    · rename_i hodd
      split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        let W := List.replicate (n/2) 1 ++ (a+1)::L
        have hW := short_word (n/2) a k L h
        refine ⟨Or.inl (marked_cons_ne (marked_cons hW ?_) (by decide)),?_⟩
        · intro _ hb
          obtain ⟨hkn,_,_⟩ := block_shift (n/2) k a L hz hb
          have hm : n%3=0 := by cases hr with | one _ _ hm => exact hm
          omega
        · simp [PhaseNoShort]
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        have hm : 3≤m+1 := by cases hr with | cons _ _ _ _ h _ => exact h
        refine ⟨Or.inl (marked_cons_ne (short_word (n/2) a k L h) (by omega)),?_⟩
        cases R' <;> simp [PhaseNoShort,mkGap]

theorem short_step {k : Nat} {s s' : Section} {t : Nat}
    (hk : k=3 ∨ k=4) (h : ShortSafe k s) (hz : PhaseZeroPair s) (hr : RightGood s.right)
    (hguard : ¬ BadContinuation s) (he : wholeStep s=some (t,s')) :
    ShortSafe k s' ∧ PhaseNoShort k s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact ⟨short_reset h,short_phase_reset h⟩
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact ⟨short_reset h,short_phase_reset h⟩
  · rename_i n R'
    have hh := short_ordinary h (by simp)
    exact short_sweep k _ n _ R' hk (marked_tail hh) (hz rfl) hr
      (fun hR hn ha hL => hguard ⟨rfl,hn,hR,ha,hL⟩) he
  · rename_i n R'
    split at he
    · contradiction
    · rename_i hn
      obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'
      have hh := short_ordinary h (by simp)
      refine ⟨Or.inl (marked_cons_ne (marked_tail hh) (by omega)),?_⟩
      cases R' <;> simp [PhaseNoShort,mkGap]
  · contradiction

#print axioms zeroPair_step
#print axioms short_step
end BB6Coverage.Agent47H081

namespace BB6Coverage.Agent47H081

theorem block_zero_of_digits (L : List Nat) (h0 : L.headD 0=0) (h1 : L.tail.headD 0=1) :
    OneBlock 0 L := by
  cases L with
  | nil => simp at h1
  | cons a L =>
    cases L with
    | nil => simp at h1
    | cons b L =>
      simp [OneBlock,List.cons_prefix_cons] at *
      exact ⟨h0.symm,h1.symm⟩

theorem block_cons_of_digits (k : Nat) (L : List Nat) (h1 : L.headD 0=1) (h : OneBlock k L.tail) :
    OneBlock (k+1) L := by
  cases L with
  | nil => simp at h1
  | cons a L => exact (block_succ _ _ _).mpr ⟨h1,h⟩

theorem block_tail (k : Nat) (L : List Nat) (h : OneBlock (k+1) L) : OneBlock k L.tail := by
  cases L with
  | nil => exact False.elim (block_nil _ h)
  | cons a L => exact (block_succ _ _ _).mp h |>.2

def ShortTwo (k : Nat) (s : Section) : Prop := NoMarked 2 k s.left.tail

theorem short_two_word (j a k : Nat) (L : List Nat) (h : NoMarked 2 k L)
    (hphase : ¬ OneBlock (k+1) (a::L)) : NoMarked 2 k (List.replicate j 1 ++ (a+1)::L) := by
  apply marked_ones j _ (by decide)
  apply marked_cons h
  intro ha hb
  exact hphase ((block_succ _ _ _).mpr ⟨by omega,hb⟩)

theorem short_two_sweep (k a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (h : NoMarked 2 k L) (hp : ¬ OneBlock (k+1) (a::L))
    (he : sweep1 a L n R=some (t,s)) : ShortTwo k s := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s; exact marked_cons_ne (short_two_word _ _ _ _ h hp) (by decide)
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; exact marked_cons_ne (short_two_word _ _ _ _ h hp) (by decide)
      · contradiction
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; exact short_two_word _ _ _ _ h hp

theorem short_two_reset {k : Nat} {s : Section} (h : ShortTwo k s) :
    ShortTwo k (resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right) := by
  have hh := marked_tail (marked_tail h)
  cases hr : s.right <;> by_cases ha : s.left.headD 0=0 <;> simpa only [ShortTwo,resetOut,ha,ite_true,ite_false] using hh

theorem short_two_step {k : Nat} {s s' : Section} {t : Nat} (h : ShortTwo k s)
    (hp : PhaseNoShort (k+1) s) (he : wholeStep s=some (t,s')) : ShortTwo k s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact short_two_reset h
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact short_two_reset h
  · exact short_two_sweep _ _ _ _ _ h (block_pad _ (hp rfl)) he
  · split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; exact h
  · contradiction

def ResetShort (k : Nat) (s : Section) : Prop := (s.gap=0 ∨ s.gap=3) ∧ OneBlock k s.left

def TwoShortThreat (k : Nat) (s : Section) : Prop := s.gap=2 ∧
  OneBlock k ((s.left.headD 0+s.right.headD 0)::s.left.tail)

theorem reset_avoid_short {k : Nat} {s : Section} (h0 : ShortSafe (k+1) s) (h2 : ShortTwo k s) :
    ¬ ResetShort k (resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right) := by
  cases hr : s.right <;> by_cases ha : s.left.headD 0=0 <;> simp only [ResetShort,resetOut,ha,ite_true,ite_false]
  all_goals intro ⟨hg,hb⟩
  all_goals rcases hg with hg|hg; try omega
  all_goals first
    | have hb1 : s.left.tail.headD 0=1 := by omega
      have hblock : OneBlock (k+1) s.left.tail := block_cons_of_digits k _ hb1 hb
      rcases h0 with h0|h0
      · exact (marked_pad s.left h0).2 ha hblock
      · exact (by omega : False)
    | have hb2 : s.left.tail.headD 0=2 := by omega
      exact (marked_pad s.left.tail h2).2 hb2 hb

theorem reset_twoShort_to_reset2 {k : Nat} {s : Section} (hk : k=2 ∨ k=3)
    (hg : s.gap=0 ∨ s.gap=3)
    (h : TwoShortThreat k (resetOut (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right)) : ResetShort 2 s := by
  cases hr : s.right <;> by_cases ha : s.left.headD 0=0 <;> simp only [TwoShortThreat,resetOut,ha,ite_true,ite_false,List.headD_cons] at h
  all_goals rcases h with ⟨hgap,hblock⟩
  all_goals
    have hkp : k-1+1=k := by omega
    rw [←hkp] at hblock
    have hh := block_head (k-1) _ hblock
    simp only [hr,List.headD_cons] at hh
    try omega
  all_goals
    have ha1 : s.left.headD 0=1 := by omega
    have hb1 : s.left.tail.headD 0=1 := by omega
    have hc0 : s.left.tail.tail.headD 0=0 := by omega
    have htail := block_tail (k-1) _ hblock
    have hd1 : s.left.tail.tail.tail.headD 0=1 := by
      apply block_head (k-2)
      rwa [show k-2+1=k-1 by omega]
    exact ⟨hg,block_cons_of_digits 1 _ ha1 (block_cons_of_digits 0 _ hb1 (block_zero_of_digits _ hc0 hd1))⟩

theorem sweep_avoid_reset_short (k a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (hk : k=2 ∨ k=3) (hr : RightGood (n::R)) (he : sweep1 a L n R=some (t,s)) : ¬ ResetShort k s := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s
      intro hb
      have hblock := hb.2
      rw [←show k-1+1=k by omega] at hblock
      have hh := block_head (k-1) _ hblock
      simp [mkGap] at hh
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        intro hb
        have hblock := hb.2
        rw [←show k-1+1=k by omega] at hblock
        have h := block_tail (k-1) _ hblock
        rw [←show k-2+1=k-1 by omega] at h
        have hh := block_head (k-2) _ h
        simp at hh
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s
        have hm : 3≤m+1 := by cases hr with | cons _ _ _ _ h _ => exact h
        intro hb
        have hblock := hb.2
        rw [←show k-1+1=k by omega] at hblock
        have hh := block_head (k-1) _ hblock
        simp [mkGap] at hh
        omega

theorem reset_short_step {k : Nat} {s s' : Section} {t : Nat} (hk : k=2 ∨ k=3)
    (h0 : ShortSafe (k+1) s) (h2 : ShortTwo k s) (ht : ¬ TwoShortThreat k s)
    (hr : RightGood s.right) (he : wholeStep s=some (t,s')) : ¬ ResetShort k s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact reset_avoid_short h0 h2
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact reset_avoid_short h0 h2
  · exact sweep_avoid_reset_short _ _ _ _ _ hk hr he
  · split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; intro hb; exact ht ⟨rfl,hb.2⟩
  · contradiction

theorem two_short_step {k : Nat} {s s' : Section} {t : Nat} (hk : k=2 ∨ k=3)
    (h : ¬ ResetShort 2 s) (he : wholeStep s=some (t,s')) : ¬ TwoShortThreat k s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact fun hb => h (reset_twoShort_to_reset2 hk (Or.inl rfl) hb)
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact fun hb => h (reset_twoShort_to_reset2 hk (Or.inr rfl) hb)
  · exact fun hb => sweep1_not_two _ _ _ _ he hb.1
  · rename_i n R'
    split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; intro hb; have h := hb.1
      change (if R'.isEmpty then 0 else 3)=2 at h
      split at h <;> contradiction
  · contradiction

structure ShortClean (s : Section) : Prop where
  zeroPair : PhaseZeroPair s
  safe3 : ShortSafe 3 s
  safe4 : ShortSafe 4 s
  phase3 : PhaseNoShort 3 s
  phase4 : PhaseNoShort 4 s
  two2 : ShortTwo 2 s
  two3 : ShortTwo 3 s
  reset2 : ¬ ResetShort 2 s
  reset3 : ¬ ResetShort 3 s
  threat2 : ¬ TwoShortThreat 2 s
  threat3 : ¬ TwoShortThreat 3 s

theorem short_initial : ShortClean initialSection := by
  constructor <;> simp [initialSection,PhaseZeroPair,ShortSafe,NoMarked,PhaseNoShort,ShortTwo,ResetShort,TwoShortThreat,OneBlock,List.replicate_succ,List.cons_prefix_cons]

theorem short_clean_step {s s' : Section} {t : Nat} (h : ShortClean s) (hl : LanguageClean s)
    (hr : RightGood s.right) (hbad : ¬ BadContinuation s) (he : wholeStep s=some (t,s')) : ShortClean s' := by
  obtain ⟨h3,hp3⟩ := short_step (Or.inl rfl) h.safe3 h.zeroPair hr hbad he
  obtain ⟨h4,hp4⟩ := short_step (Or.inr rfl) h.safe4 h.zeroPair hr hbad he
  exact ⟨zeroPair_step hl he,h3,h4,hp3,hp4,
    short_two_step h.two2 h.phase3 he,short_two_step h.two3 h.phase4 he,
    reset_short_step (Or.inl rfl) h.safe3 h.two2 h.threat2 hr he,
    reset_short_step (Or.inr rfl) h.safe4 h.two3 h.threat3 hr he,
    two_short_step (Or.inl rfl) h.reset2 he,two_short_step (Or.inr rfl) h.reset2 he⟩

theorem short_no11101 {s : Section} (h : ShortClean s) : ¬ Reset11101 s := by
  intro hb
  exact h.reset3 ⟨hb.1,block_cons_of_digits 2 _ hb.2.1 (block_cons_of_digits 1 _ hb.2.2.1
    (block_cons_of_digits 0 _ hb.2.2.2.1 (block_zero_of_digits _ hb.2.2.2.2.1 hb.2.2.2.2.2)))⟩

#print axioms short_clean_step
#print axioms short_no11101
end BB6Coverage.Agent47H081
