import H081Small

namespace BB6Coverage.Agent47H081
open BB6Coverage Agent31Pump

def Prefix201 (L : List Nat) : Prop := L.headD 0=2 ∧ L.tail.headD 0=0 ∧ L.tail.tail.headD 0=1

theorem avoid201_iff (s : Section) : Avoid201 s ↔ ¬ Prefix201 s.left := by
  unfold Avoid201 Prefix201
  constructor
  · intro h ⟨a,b,c⟩; exact h a b c
  · intro h a b c; exact h ⟨a,b,c⟩

theorem ones_head_pos (k a : Nat) (L : List Nat) : 0<(List.replicate k 1 ++ (a+1)::L).headD 0 := by
  cases k <;> simp [List.replicate_succ]

theorem sweep1_avoid201 (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (h : sweep1 a L n R=some (t,s)) : Avoid201 s := by
  unfold sweep1 at h
  split at h
  · contradiction
  · split at h
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
      subst s; simp [Avoid201,mkGap]
    · split at h
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst s; simp [Avoid201]
      · contradiction
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst s
        have hp := ones_head_pos (n/2) a L
        intro _ hz
        change (List.replicate (n/2) 1 ++ (a+1)::L).headD 0=0 at hz
        omega

theorem reset_prefix201 (a b : Nat) (L R : List Nat) : Prefix201 (resetOut a b L R).left ↔ Prefix201 L := by
  cases R <;> by_cases ha : a=0 <;> simp only [resetOut,ha,ite_true,ite_false]

/-- Inputs to phase 2 which would produce the bad reset prefix. -/
def TwoThreat (s : Section) : Prop := s.gap=2 ∧ s.left.headD 0+s.right.headD 0=2 ∧ s.left.tail.headD 0=0 ∧ s.left.tail.tail.headD 0=1

theorem reset_twoThreat (a b : Nat) (L R : List Nat) (h : TwoThreat (resetOut a b L R)) :
    (a=1 ∧ b=1 ∧ L.headD 0=1 ∧ L.tail.headD 0=0 ∧ L.tail.tail.headD 0=1) ∨
    (a=2 ∧ b=1 ∧ L.headD 0=0 ∧ L.tail.headD 0=0 ∧ L.tail.tail.headD 0=1) := by
  cases R <;> by_cases ha : a=0
  · simp only [TwoThreat,resetOut,ha,ite_true,List.headD_cons] at h; omega
  · simp only [TwoThreat,resetOut,ha,ite_false,List.headD_cons] at h
    rcases h with ⟨hg,hs,h0,h1⟩
    by_cases h : a=1
    · exact Or.inl ⟨h,by omega,by omega,h0,h1⟩
    · exact Or.inr ⟨by omega,by omega,by omega,h0,h1⟩
  · simp only [TwoThreat,resetOut,ha,ite_true,List.headD_cons] at h; omega
  · simp only [TwoThreat,resetOut,ha,ite_false,List.headD_cons] at h
    rcases h with ⟨hg,hs,h0,h1⟩
    by_cases h : a=1
    · exact Or.inl ⟨h,by omega,by omega,h0,h1⟩
    · exact Or.inr ⟨by omega,by omega,by omega,h0,h1⟩

/-- A newly reached bad reset prefix can only have been exposed by a reset
    or created by a phase-two sum. Phase-one sweeps cannot produce it. -/
theorem bad201_predecessor {s s' : Section} {t : Nat} (he : wholeStep s=some (t,s'))
    (hb : Prefix201 s'.left) :
    ((s.gap=0 ∨ s.gap=3) ∧ Prefix201 s.left.tail.tail) ∨ TwoThreat s := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    exact Or.inl ⟨Or.inl rfl,(reset_prefix201 _ _ _ _).mp hb⟩
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    exact Or.inl ⟨Or.inr rfl,(reset_prefix201 _ _ _ _).mp hb⟩
  · exact False.elim ((avoid201_iff _).mp (sweep1_avoid201 _ _ _ _ he) hb)
  · split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'
      exact Or.inr ⟨rfl,hb⟩
  · contradiction

theorem sweep1_not_two (a n : Nat) (L R : List Nat) {t : Nat} {s : Section}
    (h : sweep1 a L n R=some (t,s)) : s.gap≠2 := by
  unfold sweep1 at h
  split at h
  · contradiction
  · split at h
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
      subst s; cases R <;> simp [mkGap]
    · split at h
      · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst s; simp
      · contradiction
      · rename_i m R'
        obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst s; cases R' <;> simp [mkGap]

def ResetThreat (s : Section) : Prop := (s.gap=0 ∨ s.gap=3) ∧
  ((s.left.headD 0=1 ∧ s.left.tail.headD 0=1 ∧ s.left.tail.tail.headD 0=1 ∧
      s.left.tail.tail.tail.headD 0=0 ∧ s.left.tail.tail.tail.tail.headD 0=1) ∨
    (s.left.headD 0=2 ∧ s.left.tail.headD 0=1 ∧ s.left.tail.tail.headD 0=0 ∧
      s.left.tail.tail.tail.headD 0=0 ∧ s.left.tail.tail.tail.tail.headD 0=1))

theorem twoThreat_predecessor {s s' : Section} {t : Nat} (he : wholeStep s=some (t,s'))
    (hb : TwoThreat s') : ResetThreat s := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    exact ⟨Or.inl rfl,reset_twoThreat _ _ _ _ hb⟩
  · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst s'
    exact ⟨Or.inr rfl,reset_twoThreat _ _ _ _ hb⟩
  · exact False.elim (sweep1_not_two _ _ _ _ he hb.1)
  · split at he
    · contradiction
    · obtain ⟨_,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst s'
      have hh := hb.1
      change (if List.isEmpty _ then 0 else 3)=2 at hh
      split at hh <;> contradiction
  · contradiction

#print axioms bad201_predecessor
#print axioms twoThreat_predecessor
end BB6Coverage.Agent47H081
