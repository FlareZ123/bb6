import H081Potential

namespace BB6Coverage.Agent47H081

/-- Under a fixed mass, a phase-one chain can only consume right runs.
After it exits phase one, reset/transfer operations decrease shortRank. -/
def phaseRank (s : Section) : Nat := if s.gap=1 then s.right.length+1 else 0

def shortRank (s : Section) : Nat := 2*s.left.length + (if s.gap=2 then 3 else 0)

def plateauRank (s : Section) : Nat × Nat := (phaseRank s,shortRank s)

theorem reset_mass_bzero (a : Nat) (L R : List Nat) (g : Nat) (hg : g≠1) :
    massPotential ⟨a::0::L,g,R⟩ + 1 ≤ massPotential (resetOut a 0 L R) := by
  by_cases ha : a=0
  · have hL := tailWeight_le_leftWeight' 2 L (by decide)
    cases R <;> simp [massPotential,leftWeight,resetOut,ha,hg,tailWeight,digitWeight] at * <;> omega
  · have h := reset_mass a 0 L R g hg
    simpa [ha] using h

theorem resetFour_mass_bzero (a : Nat) (L R : List Nat) :
    massPotential ⟨a::0::L,4,R⟩ + 1 ≤ massPotential (resetFour a 0 L R) := by
  by_cases ha : a=0
  · have hL := tailWeight_le_leftWeight' 2 L (by decide)
    simp [massPotential,leftWeight,resetFour,ha,tailWeight,digitWeight] at * <;> omega
  · have h := resetFour_mass a 0 L R
    simpa [ha] using h

theorem tail2_short (L : List Nat) (hb : L.tail.headD 0≠0) :
    2*L.tail.tail.length+3 < 2*L.length := by
  cases L with
  | nil => simp at hb
  | cons a L =>
    cases L with
    | nil => simp at hb
    | cons b L => simp; omega

theorem reset_plateau (L R : List Nat) (g : Nat) (hg : g≠1)
    (hv : massPotential ⟨L,g,R⟩ =
      massPotential (resetOut (L.headD 0) (L.tail.headD 0) L.tail.tail R)) :
    Prod.Lex (·<·) (·<·) (plateauRank (resetOut (L.headD 0) (L.tail.headD 0) L.tail.tail R))
      (plateauRank ⟨L,g,R⟩) := by
  let a := L.headD 0
  let b := L.tail.headD 0
  let T := L.tail.tail
  let s' := resetOut a b T R
  change massPotential ⟨L,g,R⟩=massPotential s' at hv
  have hb : b≠0 := by
    intro h0
    have hh := reset_mass_bzero a T R g hg
    rw [massPotential_front2 L R g] at hv
    change massPotential ⟨a::b::T,g,R⟩ = massPotential (resetOut a b T R) at hv
    rw [h0] at hv
    omega
  have hg' : s'.gap≠1 := fun hh => hb ((resetOut_gap_one a b T R).mp hh).2
  have hleft : s'.left = T := by
    unfold s' resetOut
    cases R <;> by_cases ha : a=0 <;> simp [ha]
  have h1 : phaseRank s'=0 := by simp [phaseRank,hg']
  have h2 : phaseRank ⟨L,g,R⟩=0 := by simp [phaseRank,hg]
  have h3 : shortRank s' ≤ 2*T.length+3 := by
    unfold shortRank
    rw [hleft]
    split <;> omega
  have h4 : 2*T.length+3 < 2*L.length := tail2_short L hb
  have h5 : 2*L.length ≤ shortRank ⟨L,g,R⟩ := by simp only [shortRank]; omega
  change Prod.Lex (·<·) (·<·) (phaseRank s',shortRank s') (phaseRank ⟨L,g,R⟩,shortRank ⟨L,g,R⟩)
  rw [h1,h2]
  exact Prod.Lex.right 0 (by omega)

theorem resetFour_plateau (L R : List Nat)
    (hv : massPotential ⟨L,4,R⟩ =
      massPotential (resetFour (L.headD 0) (L.tail.headD 0) L.tail.tail R)) :
    Prod.Lex (·<·) (·<·) (plateauRank (resetFour (L.headD 0) (L.tail.headD 0) L.tail.tail R))
      (plateauRank ⟨L,4,R⟩) := by
  let a := L.headD 0
  let b := L.tail.headD 0
  let T := L.tail.tail
  let s' := resetFour a b T R
  change massPotential ⟨L,4,R⟩=massPotential s' at hv
  have hb : b≠0 := by
    intro h0
    have hh := resetFour_mass_bzero a T R
    rw [massPotential_front2 L R 4] at hv
    change massPotential ⟨a::b::T,4,R⟩ = massPotential (resetFour a b T R) at hv
    rw [h0] at hv
    omega
  have hg' : s'.gap≠1 := fun hh => hb ((resetFour_gap_one a b T R).mp hh).2
  have hleft : s'.left = T := by
    unfold s' resetFour
    by_cases ha : a=0 <;> simp [ha]
  have h1 : phaseRank s'=0 := by simp [phaseRank,hg']
  have h2 : phaseRank ⟨L,4,R⟩=0 := by rfl
  have h3 : shortRank s' ≤ 2*T.length+3 := by
    unfold shortRank
    rw [hleft]
    split <;> omega
  have h4 : 2*T.length+3 < 2*L.length := tail2_short L hb
  have h5 : 2*L.length ≤ shortRank ⟨L,4,R⟩ := by simp only [shortRank]; omega
  change Prod.Lex (·<·) (·<·) (phaseRank s',shortRank s') (phaseRank ⟨L,4,R⟩,shortRank ⟨L,4,R⟩)
  rw [h1,h2]
  exact Prod.Lex.right 0 (by omega)

theorem sweep_phaseRank {a n : Nat} {L R : List Nat} {t : Nat} {s : Section}
    (h : sweep1 a L n R=some (t,s)) :
    phaseRank s < phaseRank ⟨a::L,1,n::R⟩ := by
  unfold sweep1 at h
  split at h
  · contradiction
  · split at h
    · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
      subst t; subst s
      cases R <;> simp [phaseRank,mkGap] <;> omega
    · split at h
      · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst t; subst s
        simp [phaseRank]
      · contradiction
      · rename_i m R'
        obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst t; subst s
        cases R' <;> simp [phaseRank,mkGap] <;> omega

theorem wholeStep_plateau {s s' : Section} {t : Nat}
    (he : wholeStep s=some (t,s')) (hv : massPotential s=massPotential s') :
    Prod.Lex (·<·) (·<·) (plateauRank s') (plateauRank s) := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst t; subst s'
    exact reset_plateau L [] 0 (by decide) hv
  · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst t; subst s'
    exact reset_plateau L R 3 (by decide) hv
  · rename_i n R'
    exact Prod.Lex.left _ _ (sweep_phaseRank he)
  · rename_i n R'
    split at he
    · contradiction
    · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst t; subst s'
      have h1 : phaseRank (mkGap ((L.headD 0+n)::L.tail) 3 R')=0 := by
        cases R' <;> simp [phaseRank,mkGap]
      have h2 : phaseRank ⟨L,2,n::R'⟩=0 := by rfl
      have h3 : shortRank (mkGap ((L.headD 0+n)::L.tail) 3 R') < shortRank ⟨L,2,n::R'⟩ := by
        cases R' <;> cases L <;> simp [shortRank,mkGap] <;> omega
      change Prod.Lex (·<·) (·<·)
        (phaseRank (mkGap ((L.headD 0+n)::L.tail) 3 R'),_) (phaseRank ⟨L,2,n::R'⟩,_)
      rw [h1,h2]
      exact Prod.Lex.right 0 h3
  · contradiction

theorem extendedStep_plateau {s s' : Section} {t : Nat}
    (he : extendedStep s=some (t,s')) (hv : massPotential s=massPotential s') :
    Prod.Lex (·<·) (·<·) (plateauRank s') (plateauRank s) := by
  unfold extendedStep at he
  split at he
  · rename_i hg
    obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst t; subst s'
    rcases s with ⟨L,g,R⟩
    change g=4 at hg
    subst g
    exact resetFour_plateau L R hv
  · exact wholeStep_plateau he hv

def boundedRank (B : Nat) (s : Section) : Nat × (Nat × Nat) :=
  (B-massPotential s,plateauRank s)

theorem boundedRank_step (B : Nat) {s s' : Section} {t : Nat}
    (he : extendedStep s=some (t,s')) (hb : massPotential s'≤B) :
    Prod.Lex (·<·) (Prod.Lex (·<·) (·<·)) (boundedRank B s') (boundedRank B s) := by
  have h := extendedStep_mass he
  have hv : massPotential s ≤ massPotential s' := by omega
  by_cases heq : massPotential s=massPotential s'
  · unfold boundedRank
    rw [heq]
    exact Prod.Lex.right _ (extendedStep_plateau he heq)
  · exact Prod.Lex.left _ _ (by change B-massPotential s' < B-massPotential s; omega)

theorem localLexWF {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellFounded r) (hs : WellFounded s) : WellFounded (Prod.Lex r s) := by
  constructor
  intro p
  rcases p with ⟨a,b⟩
  induction a using hr.induction generalizing b with
  | h a iha =>
    induction b using hs.induction with
    | h b ihb =>
      apply Acc.intro
      intro q hq
      rcases q with ⟨a',b'⟩
      cases hq
      · apply iha; assumption
      · apply ihb; assumption

/-- No infinite trajectory of defined extended macros can have bounded mass.
This is a property of the numeric dynamics, not an assertion that the
authentic blank-root path has defined steps forever. -/
theorem mass_unbounded_of_path (S : Nat → Section)
    (h : ∀ i, ∃ t, extendedStep (S i)=some (t,S (i+1))) (B : Nat) :
    ∃ i, B < massPotential (S i) := by
  by_cases hex : ∃ i, B < massPotential (S i)
  · exact hex
  exfalso
  have hn : ∀ i, massPotential (S i)≤B := by
    intro i
    exact Nat.le_of_not_gt (fun hi => hex ⟨i,hi⟩)
  have wf : WellFounded (Prod.Lex (·<·) (Prod.Lex (·<·) (·<·)) :
      (Nat × (Nat × Nat)) → (Nat × (Nat × Nat)) → Prop) :=
    localLexWF Nat.lt_wfRel.wf (localLexWF Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  have impossible : ∀ r : Nat × (Nat × Nat), ∀ i, boundedRank B (S i)=r → False := by
    intro r
    induction r using wf.induction with
    | h r ih =>
      intro i hi
      obtain ⟨t,he⟩ := h i
      have hd := boundedRank_step B he (hn (i+1))
      rw [hi] at hd
      exact ih _ hd (i+1) rfl
  exact impossible _ 0 rfl

#print axioms extendedStep_plateau
#print axioms mass_unbounded_of_path

end BB6Coverage.Agent47H081
