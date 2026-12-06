import D116A1Phases
namespace BB6.Agent7D116A1PhaseLanguage
open BB6.Agent7D116A1RunTokens BB6.Agent7D116A1Phases

mutual
def normal : List Nat → Bool
  | [] => true
  | 0::_ => false
  | 1::G => pending G
  | 2::_ => true
  | 3::G => normal G
  | _::_ => true
def pending : List Nat → Bool
  | [] => true
  | 0::_ => true
  | 1::G => normal G
  | 2::G => pending G
  | 3::G => normal G
  | 4::G => normal G
  | _::_ => true
end

theorem normalGood (G : List Nat) (h : normal G = true) : RightGood G := by
  cases G with
  | nil => simp [RightGood]
  | cons n G =>
    cases n with
    | zero => simp [normal] at h
    | succ n => simp [RightGood]

theorem language (G : List Nat) :
    (normal G = true → AOK G) ∧ (pending G = true → AOK (1::G)) := by
  induction G with
  | nil => exact ⟨fun _ => .nil,fun _ => .oneEnd⟩
  | cons n G ih =>
    cases n with
    | zero =>
      constructor
      · simp [normal]
      · intro _
        cases G with
        | nil => exact .oneZeroEnd
        | cons k G => exact .oneZero k G
    | succ n =>
      cases n with
      | zero =>
        exact ⟨fun h => ih.2 h,fun h => .oneOne G (normalGood G h) (ih.1 h)⟩
      | succ n =>
        cases n with
        | zero => exact ⟨fun _ => .two G,fun h => .oneTwo G (ih.2 h)⟩
        | succ n =>
          cases n with
          | zero =>
            exact ⟨fun h => .three G (normalGood G h) (ih.1 h),
              fun h => .oneThree G (normalGood G h) (ih.1 h)⟩
          | succ n =>
            cases n with
            | zero =>
              exact ⟨fun _ => .large 0 G,fun h => .oneLarge 0 G (.three G (normalGood G h) (ih.1 h))⟩
            | succ n =>
              exact ⟨fun _ => .large (n+1) G,fun _ => .oneLarge (n+1) G (.large n G)⟩

theorem language_back {G : List Nat} (h : AOK G) : normal G = true := by
  induction h with
  | nil => rfl
  | two G => rfl
  | large k G => rfl
  | oneEnd => rfl
  | oneZeroEnd => rfl
  | oneZero k G => rfl
  | three G hg h ih => exact ih
  | oneOne G hg h ih => exact ih
  | oneThree G hg h ih => exact ih
  | oneTwo G h ih => exact ih
  | oneLarge k G h ih =>
    cases k with
    | zero => exact ih
    | succ k => rfl

theorem language_iff (G : List Nat) : normal G = true ↔ AOK G :=
  ⟨(language G).1,language_back⟩
#print axioms language_iff
end BB6.Agent7D116A1PhaseLanguage
