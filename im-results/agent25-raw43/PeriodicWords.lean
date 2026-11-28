import SweepPumping
namespace BB6Coverage.Agent25PeriodicWords
open BB6Coverage.Agent31Pump
inductive Atom where
  | bit (b : Bool)
  | block (p : List Bool)
  deriving DecidableEq
abbrev Word := List Atom

def eval (n : Nat) : Word → List Bool
  | [] => []
  | .bit b :: xs => b :: eval n xs
  | .block p :: xs => rep p n ++ eval n xs

def pushBit (b : Bool) : Word → Word
  | .block p :: xs =>
    if p.getLast? = some b then .block (b :: p.dropLast) :: pushBit b xs
    else .bit b :: .block p :: xs
  | xs => .bit b :: xs

def normalize : Word → Word
  | [] => []
  | .bit b :: xs => pushBit b (normalize xs)
  | .block p :: xs => .block p :: normalize xs

theorem push_sound (n : Nat) (b : Bool) (e : Word) : eval n (pushBit b e) = b :: eval n e := by
  induction e with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | bit c => rfl
    | block p =>
      by_cases h : p.getLast? = some b
      · obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp h
        simp only [pushBit,h,if_pos,List.dropLast_concat,eval,ih]
        have hr := congrArg (fun l : List Bool => l ++ eval n xs) (rotate b ys n)
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hr.symm
      · simp only [pushBit,h,if_false,eval]

theorem normalize_sound (n : Nat) (e : Word) : eval n (normalize e) = eval n e := by
  induction e with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | bit b => simp only [normalize,push_sound,eval,ih]
    | block p => simp only [normalize,eval,ih]

/-- A finite rotation-normal-form check proves equality for every repetition count. -/
theorem eq_of_norm (n : Nat) (a b : Word) (h : normalize a = normalize b) : eval n a = eval n b := by
  rw [← normalize_sound n a,← normalize_sound n b,h]
#print axioms eq_of_norm
end BB6Coverage.Agent25PeriodicWords
