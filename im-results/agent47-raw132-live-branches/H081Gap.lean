import H081Section

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

/-- The three-gap model's only obstruction on a well-formed right stack
    is a noncanonical gap. -/
def GapGood (s : Section) : Prop :=
  (s.gap=0 ∧ s.right=[]) ∨ (1≤s.gap ∧ s.gap≤3 ∧ s.right≠[])

theorem sweep1_total (a n : Nat) (L R : List Nat) (h : RightGood (n::R)) :
    ∃ t s, sweep1 a L n R=some (t,s) := by
  unfold sweep1
  have hn := rightGood_head h
  split
  · omega
  · split
    · exact ⟨_,_,rfl⟩
    · cases R with
      | nil => exact ⟨_,_,rfl⟩
      | cons m R =>
        have hm := rightGood_head (rightGood_tail h)
        cases m with
        | zero => omega
        | succ m => exact ⟨_,_,rfl⟩

theorem wholeStep_total (s : Section) (hr : RightGood s.right) (hg : GapGood s) :
    ∃ t s', wholeStep s=some (t,s') := by
  rcases s with ⟨L,g,R⟩
  rcases hg with ⟨rfl,rfl⟩ | ⟨h1,h3,hn⟩
  · exact ⟨_,_,rfl⟩
  · change 1≤g at h1
    change g≤3 at h3
    have h : g=1 ∨ g=2 ∨ g=3 := by omega
    cases R with
    | nil => contradiction
    | cons n R =>
      rcases h with rfl|rfl|rfl
      · exact sweep1_total _ _ _ _ hr
      · have hp := rightGood_head hr
        unfold wholeStep
        simp only
        rw [if_neg (by omega : n≠0)]
        exact ⟨_,_,rfl⟩
      · exact ⟨_,_,rfl⟩

theorem mkGap_good (L : List Nat) (g : Nat) (R : List Nat) (hg : 1≤g ∧ g≤3) :
    GapGood (mkGap L g R) := by
  cases R with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons n R => exact Or.inr ⟨hg.1,hg.2,by simp [mkGap]⟩

theorem sweep1_gap {a n : Nat} {L R : List Nat} {t : Nat} {s : Section}
    (h : sweep1 a L n R=some (t,s)) : GapGood s := by
  unfold sweep1 at h
  split at h
  · contradiction
  · split at h
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
      subst s; exact mkGap_good _ _ _ (by omega)
    · split at h
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst s; exact Or.inl ⟨rfl,rfl⟩
      · contradiction
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst s; exact mkGap_good _ _ _ (by omega)

theorem reset_gap_iff (a b : Nat) (L R : List Nat) :
    GapGood (resetOut a b L R) ↔ (a=0 → b≤1) ∧ (a≠0 → b≤2) := by
  cases R <;> by_cases ha : a=0 <;> simp [GapGood,resetOut,ha] <;> omega

/-- A fourth gap cell is not a halt: it separates the new length-three
    run from the old right stack by exactly one zero. -/
theorem sect_reset_four (a b : Nat) (L R : List Nat) :
    LiveAt (8+a+b) (sect (a::b::L) 4 R) (sect L (b+1) (a::3::R)) := by
  apply live_exact
  simpa only [sect,digits,List.replicate_succ,List.replicate_zero,List.cons_append,List.append_assoc,List.nil_append] using reset a b (digits L) (false::digits R)

theorem sect_reset_four_zero (b : Nat) (L R : List Nat) :
    LiveAt (8+b) (sect (0::b::L) 4 R) (sect L (b+2) (3::R)) := by
  have h := sect_reset_four 0 b L R
  apply live_adjust (zeq_refl _) _ h
  refine ⟨rfl,word_refl _,?_⟩
  change WordEq (List.replicate (b+1) false ++ false :: digits (3::R))
    (List.replicate (b+2) false ++ digits (3::R))
  rw [List.replicate_succ' (n:=b+1),List.append_assoc]
  exact word_refl _

def resetFour (a b : Nat) (L R : List Nat) : Section :=
  if a=0 then ⟨L,b+2,3::R⟩ else ⟨L,b+1,a::3::R⟩

theorem resetFour_live (a b : Nat) (L R : List Nat) :
    LiveAt (8+a+b) (sect (a::b::L) 4 R) (resetFour a b L R).encode := by
  cases a with
  | zero => exact sect_reset_four_zero b L R
  | succ a => exact sect_reset_four (a+1) b L R

def extendedStep (s : Section) : Option (Nat × Section) :=
  if s.gap=4 then
    let a := s.left.headD 0
    let L := s.left.tail
    let b := L.headD 0
    some (8+a+b,resetFour a b L.tail s.right)
  else wholeStep s

theorem extendedStep_live (s : Section) {t : Nat} {s' : Section}
    (h : extendedStep s=some (t,s')) : 0<t ∧ LiveAt t s.encode s'.encode := by
  unfold extendedStep at h
  split at h
  · rename_i hg
    obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
    subst t; subst s'
    constructor
    · omega
    · have hh := resetFour_live (s.left.headD 0) (s.left.tail.headD 0) s.left.tail.tail s.right
      apply live_adjust _ (zeq_refl _) hh
      unfold Section.encode
      rw [hg]
      exact zeq_symm (left_front2 _ _ _)
  · exact wholeStep_live s h

/-- A weaker right-stack invariant valid even after a four-gap reset.
    It is sufficient to ensure both sweep modes are defined. -/
def RightPositive (R : List Nat) : Prop := ∀ n ∈ R, 0<n

theorem positive_tail {n : Nat} {R : List Nat} (h : RightPositive (n::R)) : RightPositive R := by
  intro x hx; exact h x (List.mem_cons_of_mem _ hx)

theorem positive_cons (n : Nat) (R : List Nat) (hn : 0<n) (h : RightPositive R) : RightPositive (n::R) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact hn
  · exact h _ hx

theorem positive_reset (a b : Nat) (L R : List Nat) (h : RightPositive R) : RightPositive (resetOut a b L R).right := by
  cases R with
  | nil =>
    have hr := positive_cons 3 [] (by omega) (by simp [RightPositive])
    by_cases ha : a=0
    · simpa only [resetOut,ha,ite_true] using hr
    · simpa only [resetOut,ha,ite_false] using positive_cons a _ (by omega) hr
  | cons n R =>
    have hr := positive_cons (n+3) R (by omega) (positive_tail h)
    by_cases ha : a=0
    · simpa only [resetOut,ha,ite_true] using hr
    · simpa only [resetOut,ha,ite_false] using positive_cons a _ (by omega) hr

theorem positive_resetFour (a b : Nat) (L R : List Nat) (h : RightPositive R) : RightPositive (resetFour a b L R).right := by
  have hr := positive_cons 3 R (by omega) h
  by_cases ha : a=0
  · simpa only [resetFour,ha,ite_true] using hr
  · simpa only [resetFour,ha,ite_false] using positive_cons a _ (by omega) hr

theorem positive_sweep1 {a n : Nat} {L R : List Nat} {t : Nat} {s : Section}
    (h : RightPositive (n::R)) (he : sweep1 a L n R=some (t,s)) : RightPositive s.right := by
  unfold sweep1 at he
  split at he
  · contradiction
  · split at he
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s; exact positive_tail h
    · split at he
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; simp [RightPositive]
      · contradiction
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
        subst s; exact positive_tail (positive_tail h)

theorem positive_wholeStep {s s' : Section} {t : Nat}
    (h : RightPositive s.right) (he : wholeStep s=some (t,s')) : RightPositive s'.right := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact positive_reset _ _ _ _ (by simp [RightPositive])
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact positive_reset _ _ _ _ h
  · exact positive_sweep1 h he
  · split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'; exact positive_tail h
  · contradiction

theorem positive_extendedStep {s s' : Section} {t : Nat}
    (h : RightPositive s.right) (he : extendedStep s=some (t,s')) : RightPositive s'.right := by
  unfold extendedStep at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'; exact positive_resetFour _ _ _ _ h
  · exact positive_wholeStep h he

def GapFourGood (s : Section) : Prop := GapGood s ∨ s.gap=4

theorem sweep1_positive_total (a n : Nat) (L R : List Nat) (h : RightPositive (n::R)) :
    ∃ t s, sweep1 a L n R=some (t,s) := by
  unfold sweep1
  have hn := h n (by simp)
  split
  · omega
  · split
    · exact ⟨_,_,rfl⟩
    · cases R with
      | nil => exact ⟨_,_,rfl⟩
      | cons m R =>
        have hm := h m (by simp)
        cases m with
        | zero => omega
        | succ m => exact ⟨_,_,rfl⟩

theorem wholeStep_positive_total (s : Section) (hr : RightPositive s.right) (hg : GapGood s) :
    ∃ t s', wholeStep s=some (t,s') := by
  rcases s with ⟨L,g,R⟩
  rcases hg with ⟨rfl,rfl⟩ | ⟨h1,h3,hn⟩
  · exact ⟨_,_,rfl⟩
  · change 1≤g at h1
    change g≤3 at h3
    have h : g=1 ∨ g=2 ∨ g=3 := by omega
    cases R with
    | nil => contradiction
    | cons n R =>
      rcases h with rfl|rfl|rfl
      · exact sweep1_positive_total _ _ _ _ hr
      · have hp := hr n (by simp)
        unfold wholeStep
        simp only
        rw [if_neg (by omega : n≠0)]
        exact ⟨_,_,rfl⟩
      · exact ⟨_,_,rfl⟩

theorem extendedStep_total (s : Section) (hr : RightPositive s.right) (hg : GapFourGood s) :
    ∃ t s', extendedStep s=some (t,s') := by
  unfold extendedStep
  split
  · exact ⟨_,_,rfl⟩
  · rename_i h4
    exact wholeStep_positive_total s hr (hg.resolve_right h4)

theorem reset_gap_four_iff (a b : Nat) (L R : List Nat) :
    GapFourGood (resetOut a b L R) ↔ (a=0 → b≤2) ∧ (a≠0 → b≤3) := by
  cases R <;> by_cases ha : a=0 <;> simp [GapFourGood,GapGood,resetOut,ha] <;> omega

theorem resetFour_gap_iff (a b : Nat) (L R : List Nat) :
    GapFourGood (resetFour a b L R) ↔ (a=0 → b≤2) ∧ (a≠0 → b≤3) := by
  by_cases ha : a=0 <;> simp [GapFourGood,GapGood,resetFour,ha] <;> omega

/-- The sole remaining gap-bound obligation for the four-gap model. -/
def ResetBound (s : Section) : Prop :=
  let a := s.left.headD 0
  let b := s.left.tail.headD 0
  (a=0 → b≤2) ∧ (a≠0 → b≤3)

theorem wholeStep_gap_four {s s' : Section} {t : Nat}
    (h : wholeStep s=some (t,s'))
    (hb : s.gap=0 ∨ s.gap=3 → ResetBound s) : GapFourGood s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at h
  simp only at h
  split at h
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
    subst s'; exact (reset_gap_four_iff _ _ _ _).mpr (hb (Or.inl rfl))
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
    subst s'; exact (reset_gap_four_iff _ _ _ _).mpr (hb (Or.inr rfl))
  · exact Or.inl (sweep1_gap h)
  · split at h
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
      subst s'; exact Or.inl (mkGap_good _ _ _ (by omega))
  · contradiction

theorem extendedStep_gap_four {s s' : Section} {t : Nat}
    (h : extendedStep s=some (t,s'))
    (hb : s.gap=0 ∨ s.gap=3 ∨ s.gap=4 → ResetBound s) : GapFourGood s' := by
  unfold extendedStep at h
  split at h
  · rename_i hg
    obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
    subst s'; exact (resetFour_gap_iff _ _ _ _).mpr (hb (Or.inr (Or.inr hg)))
  · exact wholeStep_gap_four h (fun he => hb (he.elim Or.inl (fun h3 => Or.inr (Or.inl h3))))

/-- To finish H081 using this model it suffices to maintain a left/coupled
    invariant I, closed under extendedStep, which implies ResetBound in
    the reset phases. Positivity and gap well-formedness are discharged here. -/
theorem unbounded_four (I : Section → Prop) (hi : I initialSection)
    (hc : ∀ s s' t, I s → extendedStep s=some (t,s') → I s')
    (hb : ∀ s, I s → s.gap=0 ∨ s.gap=3 ∨ s.gap=4 → ResetBound s) (k : Nat) :
    ∃ t, k≤t ∧ ∃ s, I s ∧ RightPositive s.right ∧ GapFourGood s ∧ LiveAt t ⟨0,[],[]⟩ s.encode := by
  induction k with
  | zero => exact ⟨1,by omega,initialSection,hi,by simp [initialSection,RightPositive],Or.inl (Or.inl ⟨rfl,rfl⟩),sect_entry⟩
  | succ k ih =>
    obtain ⟨t,ht,s,hs,hr,hg,hl⟩ := ih
    obtain ⟨d,s',he⟩ := extendedStep_total s hr hg
    obtain ⟨hp,hm⟩ := extendedStep_live s he
    exact ⟨t+d,by omega,s',hc s s' d hs he,positive_extendedStep hr he,extendedStep_gap_four he (hb s hs),live_join hl hm⟩

#print axioms wholeStep_total
#print axioms reset_gap_iff
#print axioms extendedStep_live
#print axioms unbounded_four
end BB6Coverage.Agent47H081
