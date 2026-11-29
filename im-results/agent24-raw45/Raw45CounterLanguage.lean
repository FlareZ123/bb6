import Lean.Elab.Tactic.Omega
namespace CounterLanguage
abbrev Q := Fin 14

def next (q : Q) (b : Bool) : Q :=
  let row : Fin 14 → Q × Q := fun i => match i.val with
  | 0 => (1,2) | 1 => (3,3) | 2 => (4,3) | 3 => (5,6)
  | 4 => (7,6) | 5 => (8,9) | 6 => (6,6) | 7 => (9,9)
  | 8 => (10,6) | 9 => (6,10) | 10 => (11,12) | 11 => (13,6)
  | 12 => (12,12) | _ => (0,12)
  if b then (row q).2 else (row q).1

def bad (q : Q) : Bool := [2,4,6,7,9].contains q.val

def run (q : Q) : List Bool → Q
  | [] => q
  | b::w => run (next q b) w

def Safe (q : Q) (w : List Bool) : Prop := bad (run q w) = false

instance (q : Q) (w : List Bool) : Decidable (Safe q w) := inferInstanceAs (Decidable (_ = _))

def Rel (i j : Q) : Prop := (i=0 ∧ j=0) ∨ (i=5 ∧ j=7) ∨ (i=9 ∧ j=8) ∨ (i=6 ∧ j=6)
instance (i j : Q) : Decidable (Rel i j) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

inductive Rew : List Bool → List Bool → Prop where
  | z00 (w) : Rew (false::false::w) (true::true::w)
  | z11 (w) : Rew (true::true::w) (false::true::w)
  | z011 (w) : Rew (false::true::true::w) (true::false::true::w)
  | z1001 (w) : Rew (true::false::false::true::w) (false::false::false::true::w)
  | c010 {w v} : Rew w v → Rew (false::true::false::w) (true::false::false::v)
  | c1000 {w v} : Rew w v → Rew (true::false::false::false::w) (false::false::false::false::v)
  | empty : Rew [] [true,true]
  | single0 : Rew [false] [true,true]
  | single1 : Rew [true] [false,false,false,false,true,true]
  | short01 : Rew [false,true] [true,false,false,true,true]
  | short10 : Rew [true,false] [false,false,false,false,true,true]
  | short100 : Rew [true,false,false] [false,false,false,false,true,true]

private theorem stop00 : ∀ i j : Q, Rel i j → run i [false,false] = run j [true,true] := by decide
private theorem stop11 : ∀ i j : Q, Rel i j → run i [true,true] = run j [false,true] := by decide
private theorem stop011 : ∀ i j : Q, Rel i j → run i [false,true,true] = run j [true,false,true] := by decide
private theorem stop1001 : ∀ i j : Q, Rel i j → run i [true,false,false,true] = run j [false,false,false,true] := by decide
private theorem carry010 : ∀ i j : Q, Rel i j → Rel (run i [false,true,false]) (run j [true,false,false]) := by decide
private theorem carry1000 : ∀ i j : Q, Rel i j → Rel (run i [true,false,false,false]) (run j [false,false,false,false]) := by decide
private theorem forbidden : ∀ i j : Q, Rel i j → run i [true,false,true] = 6 := by decide
private theorem bad6 (w : List Bool) : run 6 w = 6 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> exact ih
private theorem shortChecks : ∀ i j : Q, Rel i j →
  (Safe i [] → Safe j [true,true]) ∧
  (Safe i [false] → Safe j [true,true]) ∧
  (Safe i [true] → Safe j [false,false,false,false,true,true]) ∧
  (Safe i [false,true] → Safe j [true,false,false,true,true]) ∧
  (Safe i [true,false] → Safe j [false,false,false,false,true,true]) ∧
  (Safe i [true,false,false] → Safe j [false,false,false,false,true,true]) := by decide

theorem closed (w : List Bool) (i j : Q) (hr : Rel i j) (hs : Safe i w) : ∃ v, Rew w v ∧ Safe j v := by
  match w with
  | [] => exact ⟨_, .empty, (shortChecks i j hr).1 hs⟩
  | [false] => exact ⟨_, .single0, (shortChecks i j hr).2.1 hs⟩
  | [true] => exact ⟨_, .single1, (shortChecks i j hr).2.2.1 hs⟩
  | false::false::r => exact ⟨_, .z00 r, by
      change bad (run (run j [true,true]) r) = false
      rw [← stop00 i j hr]
      exact hs⟩
  | true::true::r => exact ⟨_, .z11 r, by
      change bad (run (run j [false,true]) r) = false
      rw [← stop11 i j hr]
      exact hs⟩
  | [false,true] => exact ⟨_, .short01, (shortChecks i j hr).2.2.2.1 hs⟩
  | false::true::true::r => exact ⟨_, .z011 r, by
      change bad (run (run j [true,false,true]) r) = false
      rw [← stop011 i j hr]
      exact hs⟩
  | false::true::false::r =>
    obtain ⟨v,hv,ha⟩ := closed r _ _ (carry010 i j hr) hs
    exact ⟨_, .c010 hv, ha⟩
  | [true,false] => exact ⟨_, .short10, (shortChecks i j hr).2.2.2.2.1 hs⟩
  | [true,false,false] => exact ⟨_, .short100, (shortChecks i j hr).2.2.2.2.2 hs⟩
  | true::false::true::r =>
    have h : run i (true::false::true::r) = run 6 r := by rw [← forbidden i j hr]; rfl
    have hb : bad (6 : Q) = true := by decide
    simp only [Safe,h,bad6,hb,Bool.true_eq_false] at hs
  | true::false::false::true::r => exact ⟨_, .z1001 r, by
      change bad (run (run j [false,false,false,true]) r) = false
      rw [← stop1001 i j hr]
      exact hs⟩
  | true::false::false::false::r =>
    obtain ⟨v,hv,ha⟩ := closed r _ _ (carry1000 i j hr) hs
    exact ⟨_, .c1000 hv, ha⟩
termination_by w.length

theorem stepSafe (w : List Bool) (hs : Safe 0 w) : ∃ v, Rew w v ∧ Safe 0 v := closed w 0 0 (by decide) hs

theorem initialSafe : Safe 0 [true,true] := by decide
#print axioms stepSafe
end CounterLanguage
