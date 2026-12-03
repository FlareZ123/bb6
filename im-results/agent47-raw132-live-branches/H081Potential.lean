import H081Gap

namespace BB6Coverage.Agent47H081

/-- Two units per positive nonleading left digit, with the current
    phase-one head ignored and all other heads weighted by value. -/
def digitWeight (a : Nat) : Nat := if a=0 then 0 else 2

def tailWeight : List Nat → Nat
  | [] => 0
  | a::L => digitWeight a + tailWeight L

def leftWeight (g : Nat) (L : List Nat) : Nat :=
  (if g=1 then 0 else L.headD 0) + tailWeight L.tail

def massPotential (s : Section) : Nat :=
  s.right.sum + leftWeight s.gap s.left

theorem tailWeight_append (L W : List Nat) :
    tailWeight (L++W) = tailWeight L + tailWeight W := by
  induction L with
  | nil => simp [tailWeight]
  | cons a L ih => simp [tailWeight, ih, Nat.add_assoc]

theorem tailWeight_ones (k : Nat) :
    tailWeight (List.replicate k 1) = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, tailWeight, digitWeight, ih]; omega

theorem digitWeight_le (a : Nat) : digitWeight a ≤ 2 := by
  unfold digitWeight
  split <;> omega

theorem tailWeight_le_leftWeight (g : Nat) (L : List Nat) :
    tailWeight L ≤ leftWeight g L + 2 := by
  cases L with
  | nil => simp [leftWeight,tailWeight]
  | cons a L =>
    have h := digitWeight_le a
    simp [leftWeight,tailWeight]
    split <;> omega

theorem tailWeight_le_leftWeight' (g : Nat) (L : List Nat) (hg : g≠1) :
    tailWeight L ≤ leftWeight g L + 1 := by
  cases L with
  | nil => simp [leftWeight,tailWeight]
  | cons a L =>
    cases a <;> simp [leftWeight,tailWeight,digitWeight,hg] <;> omega

theorem massPotential_front (L R : List Nat) (g : Nat) :
    massPotential ⟨L,g,R⟩ =
      massPotential ⟨L.headD 0::L.tail,g,R⟩ := by
  cases L <;> simp [massPotential,leftWeight,tailWeight,digitWeight]

theorem massPotential_front2 (L R : List Nat) (g : Nat) :
    massPotential ⟨L,g,R⟩ =
      massPotential ⟨L.headD 0::L.tail.headD 0::L.tail.tail,g,R⟩ := by
  cases L with
  | nil => simp [massPotential,leftWeight,tailWeight,digitWeight]
  | cons a L => cases L <;> simp [massPotential,leftWeight,tailWeight,digitWeight]

theorem reset_mass (a b : Nat) (L R : List Nat) (g : Nat) (hg : g≠1) :
    massPotential ⟨a::b::L,g,R⟩ +
      (if a≠0 ∧ b=0 then 1 else 0) ≤ massPotential (resetOut a b L R) := by
  have hb := digitWeight_le b
  by_cases ha : a=0
  · have hL := tailWeight_le_leftWeight' (b+2) L (by omega)
    cases R <;> simp [massPotential,leftWeight,resetOut,ha,hg,tailWeight] at * <;> omega
  · by_cases hz : b=0
    · have hL := tailWeight_le_leftWeight 1 L
      cases R <;> simp [massPotential,leftWeight,resetOut,ha,hz,hg,tailWeight,digitWeight] at * <;> omega
    · have hL := tailWeight_le_leftWeight' (b+1) L (by omega)
      cases R <;> simp [massPotential,leftWeight,resetOut,ha,hz,hg,tailWeight] at * <;> omega

theorem sweep_mass {a n : Nat} {L R : List Nat} {t : Nat} {s : Section}
    (h : sweep1 a L n R=some (t,s)) :
    massPotential ⟨a::L,1,n::R⟩ ≤ massPotential s := by
  unfold sweep1 at h
  split at h
  · contradiction
  · rename_i hn
    split at h
    · rename_i he
      obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
      subst t; subst s
      cases R <;> simp [massPotential,leftWeight,mkGap,tailWeight,tailWeight_append,
        tailWeight_ones,digitWeight] <;> omega
    · rename_i ho
      split at h
      · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst t; subst s
        simp [massPotential,leftWeight,tailWeight,tailWeight_append,tailWeight_ones,digitWeight]
        omega
      · contradiction
      · rename_i m R'
        obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj h)
        subst t; subst s
        cases R' <;> simp [massPotential,leftWeight,mkGap,tailWeight,tailWeight_append,
          tailWeight_ones,digitWeight] <;> omega

theorem resetOut_gap_one (a b : Nat) (L R : List Nat) :
    (resetOut a b L R).gap=1 ↔ a≠0 ∧ b=0 := by
  cases R <;> by_cases ha : a=0 <;> simp [resetOut,ha] <;> omega

theorem wholeStep_mass {s s' : Section} {t : Nat}
    (he : wholeStep s=some (t,s')) :
    massPotential s + (if s.gap≠1 ∧ s'.gap=1 then 1 else 0) ≤ massPotential s' := by
  rcases s with ⟨L,g,R⟩
  unfold wholeStep at he
  simp only at he
  split at he
  · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst t; subst s'
    rw [massPotential_front2 L [] 0]
    have h := reset_mass (L.headD 0) (L.tail.headD 0) L.tail.tail [] 0 (by decide)
    change _ + (if (0:Nat)≠1 ∧ (resetOut _ _ _ []).gap=1 then 1 else 0) ≤ _
    have hguard : ((0:Nat)≠1 ∧
        (resetOut (L.headD 0) (L.tail.headD 0) L.tail.tail []).gap=1) ↔
        (L.headD 0≠0 ∧ L.tail.headD 0=0) :=
      ⟨fun hh => (resetOut_gap_one _ _ _ _).mp hh.2,
        fun hh => ⟨by decide, (resetOut_gap_one _ _ _ _).mpr hh⟩⟩
    simpa only [hguard] using h
  · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst t; subst s'
    rw [massPotential_front2 L R 3]
    have h := reset_mass (L.headD 0) (L.tail.headD 0) L.tail.tail R 3 (by decide)
    change _ + (if (3:Nat)≠1 ∧ (resetOut _ _ _ R).gap=1 then 1 else 0) ≤ _
    have hguard : ((3:Nat)≠1 ∧
        (resetOut (L.headD 0) (L.tail.headD 0) L.tail.tail R).gap=1) ↔
        (L.headD 0≠0 ∧ L.tail.headD 0=0) :=
      ⟨fun hh => (resetOut_gap_one _ _ _ _).mp hh.2,
        fun hh => ⟨by decide, (resetOut_gap_one _ _ _ _).mpr hh⟩⟩
    simpa only [hguard] using h
  · rename_i n R'
    rw [massPotential_front L (n::R') 1]
    simp only [ne_eq,not_true_eq_false,false_and,ite_false,Nat.add_zero]
    exact sweep_mass he
  · rename_i n R'
    split at he
    · contradiction
    · obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj he)
      subst t; subst s'
      cases R' <;> simp [massPotential,leftWeight,mkGap] <;> omega
  · contradiction

/-- Gap four has the same mass increment as the ordinary reset:
    the new length-three run is prepended instead of merged. -/
theorem resetFour_mass (a b : Nat) (L R : List Nat) :
    massPotential ⟨a::b::L,4,R⟩ +
      (if a≠0 ∧ b=0 then 1 else 0) ≤ massPotential (resetFour a b L R) := by
  have hb := digitWeight_le b
  by_cases ha : a=0
  · have hL := tailWeight_le_leftWeight' (b+2) L (by omega)
    simp [massPotential,leftWeight,resetFour,ha,tailWeight] at * <;> omega
  · by_cases hz : b=0
    · have hL := tailWeight_le_leftWeight 1 L
      simp [massPotential,leftWeight,resetFour,ha,hz,tailWeight,digitWeight] at * <;> omega
    · have hL := tailWeight_le_leftWeight' (b+1) L (by omega)
      simp [massPotential,leftWeight,resetFour,ha,hz,tailWeight] at * <;> omega

theorem resetFour_gap_one (a b : Nat) (L R : List Nat) :
    (resetFour a b L R).gap=1 ↔ a≠0 ∧ b=0 := by
  by_cases ha : a=0 <;> simp [resetFour,ha] <;> omega

theorem extendedStep_mass {s s' : Section} {t : Nat}
    (he : extendedStep s=some (t,s')) :
    massPotential s + (if s.gap≠1 ∧ s'.gap=1 then 1 else 0) ≤ massPotential s' := by
  unfold extendedStep at he
  split at he
  · rename_i hg
    obtain ⟨ht,hs⟩ := Prod.mk.inj (Option.some.inj he)
    subst t; subst s'
    rcases s with ⟨L,g,R⟩
    change g=4 at hg
    subst g
    rw [massPotential_front2 L R 4]
    have h := resetFour_mass (L.headD 0) (L.tail.headD 0) L.tail.tail R
    change _ + (if (4:Nat)≠1 ∧ (resetFour _ _ _ R).gap=1 then 1 else 0) ≤ _
    have hguard : ((4:Nat)≠1 ∧
        (resetFour (L.headD 0) (L.tail.headD 0) L.tail.tail R).gap=1) ↔
        (L.headD 0≠0 ∧ L.tail.headD 0=0) :=
      ⟨fun hh => (resetFour_gap_one _ _ _ _).mp hh.2,
        fun hh => ⟨by decide, (resetFour_gap_one _ _ _ _).mpr hh⟩⟩
    simpa only [hguard] using h
  · exact wholeStep_mass he

#print axioms wholeStep_mass
#print axioms extendedStep_mass

end BB6Coverage.Agent47H081
