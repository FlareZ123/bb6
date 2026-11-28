import FARCheck
import SparseBlankDelay

namespace BB6.Agent46Raw13Coupled6Quotient
open BB6Coverage BB6.Agent13BlankDelay

def complete (e f : Bool) (t : Transition) : Machine := fun s =>
  match s.1.val, s.2 with
  | 0, false => some ⟨true,true,1⟩
  | 0, true => some ⟨true,false,3⟩
  | 1, false => some ⟨true,true,2⟩
  | 1, true => some ⟨false,true,1⟩
  | 2, false => some ⟨true,false,0⟩
  | 2, true => some ⟨true,true,4⟩
  | 3, false => some ⟨true,false,5⟩
  | 3, true => some ⟨false,false,0⟩
  | 4, false => some ⟨true,false,0⟩
  | 4, true => some ⟨true,true,if e then 4 else 2⟩
  | 5, false => some ⟨true,false,if f then 4 else 2⟩
  | _, _ => t

def p (e f : Bool) : PartialMachine := fun s =>
  if s = (5,true) then none else some (complete e f none s)

private theorem fin_cases6 (q : Fin 6) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega

theorem literal (e f : Bool) : p e f =
    FAR.fromCodes [7,14,11,5,2,19,22,0,2,if e then 19 else 11,if f then 18 else 10,24] := by
  funext s
  rcases s with ⟨q,a⟩
  rcases fin_cases6 q with rfl|rfl|rfl|rfl|rfl|rfl <;> cases e <;> cases f <;> cases a <;> rfl

private theorem complete_known (e f : Bool) (t : Transition) (s : Slot) (h : s ≠ (5,true)) :
    complete e f t s = complete e f none s := by
  rcases s with ⟨q,a⟩
  rcases fin_cases6 q with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> first | rfl | contradiction

def mergeQ (q : Fin 6) : Fin 6 := if q = 4 then 2 else q

def mergeMove (t : Move) : Move := {t with next := mergeQ t.next}

def mergeC (c : Config) : Config := {c with state := mergeQ c.state}

def quotient (t : Transition) : Machine := fun s =>
  (complete false false t s).map mergeMove

theorem compatible_complete (e f : Bool) (t : Transition) : compatible (p e f) (complete e f t) := by
  intro s u hu
  by_cases h : s = (5,true)
  · simp [p,h] at hu
  · rw [complete_known e f t s h]
    simpa [p,h] using hu

theorem complete_of_compatible (e f : Bool) (m : Machine) (h : compatible (p e f) m) :
    m = complete e f (m (5,true)) := by
  funext s
  by_cases hs : s = (5,true)
  · subst s; rfl
  · rw [complete_known e f (m (5,true)) s hs]
    exact h s _ (by simp [p,hs])

private theorem row_quotient (e f : Bool) (t : Transition) (q : Fin 6) (a : Bool) :
    (complete e f t (q,a)).map mergeMove = quotient t (mergeQ q,a) := by
  rcases fin_cases6 q with rfl|rfl|rfl|rfl|rfl|rfl <;> cases e <;> cases f <;> cases a <;> rfl

private theorem merge_apply (c : Config) (t : Move) :
    mergeC (applyMove c t) = applyMove (mergeC c) (mergeMove t) := by rfl

theorem step_quotient (e f : Bool) (t : Transition) (c : Config) :
    (rawStep (complete e f t) c).map mergeC = rawStep (quotient t) (mergeC c) := by
  unfold rawStep
  change Option.map mergeC (Option.map (applyMove c) (complete e f t (c.state,c.tape c.head))) =
    Option.map (applyMove (mergeC c)) (quotient t (mergeQ c.state,c.tape c.head))
  rw [← row_quotient e f t c.state (c.tape c.head)]
  cases complete e f t (c.state,c.tape c.head) <;> rfl

theorem run_quotient (e f : Bool) (t : Transition) (n : Nat) (c : Config) :
    (run (complete e f t) n c).map mergeC = run (quotient t) n (mergeC c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, ← ih]
    cases run (complete e f t) n c with
    | none => rfl
    | some d => exact step_quotient e f t d

theorem same_run_status (e f e' f' : Bool) (t : Transition) (n : Nat) :
    (run (complete e f t) n blank).isSome = (run (complete e' f' t) n blank).isSome := by
  have h := (run_quotient e f t n blank).trans (run_quotient e' f' t n blank).symm
  simpa only [Option.isSome_map] using congrArg Option.isSome h

theorem same_halting (e f e' f' : Bool) (t : Transition) (n : Nat) :
    HaltsAfter (complete e f t) n ↔ HaltsAfter (complete e' f' t) n := by
  have h := same_run_status e f e' f' t n
  have h' := same_run_status e f e' f' t (n+1)
  unfold HaltsAfter
  rw [h]
  have hn : ∀ (o : Option Config), o = none ↔ o.isSome = false := by
    intro o; cases o <;> simp
  rw [hn,hn,h']

theorem same_zero (e f e' f' : Bool) (t : Transition) :
    zeroNext (complete e f t) = zeroNext (complete e' f' t) := by
  funext q
  rcases fin_cases6 q with rfl|rfl|rfl|rfl|rfl|rfl <;> cases e <;> cases f <;> cases e' <;> cases f' <;> rfl

theorem same_weight (e f e' f' : Bool) (t : Transition) (N : Nat) :
    WeightedBound N (complete e f t) ↔ WeightedBound N (complete e' f' t) := by
  unfold WeightedBound
  rw [same_zero e f e' f' t]
  constructor <;> intro h k d hk hd
  · exact h k d ((same_halting e f e' f' t k).mpr hk) hd
  · exact h k d ((same_halting e f e' f' t k).mp hk) hd

theorem cover_transfer (e f e' f' : Bool) (N : Nat) :
    Cover (WeightedBound N) (p e f) ↔ Cover (WeightedBound N) (p e' f') := by
  constructor <;> intro h
  · apply Cover.leaf
    intro m hm
    rw [complete_of_compatible e' f' m hm]
    exact (same_weight e f e' f' (m (5,true)) N).mp
      (h.sound _ (compatible_complete e f _))
  · apply Cover.leaf
    intro m hm
    rw [complete_of_compatible e f m hm]
    exact (same_weight e f e' f' (m (5,true)) N).mpr
      (h.sound _ (compatible_complete e' f' _))

/-- The halt-filled five-state quotient is the standard Skelet #26, with
    state labels A,B,C,D,F; the duplicate state E is unreachable. -/
def sk26 : Machine := quotient none

theorem sk26_literal (q : Fin 6) (a : Bool) : sk26 (q,a) =
    (FAR.fromCodes [7,14,11,5,2,11,22,0,2,11,10,24] (q,a)).getD none := by
  rcases fin_cases6 q with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> rfl

theorem halt_fill_never (e f : Bool) (hs : NeverHalts sk26) :
    NeverHalts (complete e f none) := by
  intro n
  have h := congrArg Option.isSome (run_quotient e f none n blank)
  simpa only [Option.isSome_map, show mergeC blank = blank by rfl] using h.trans (hs n)

private theorem fill_agrees (e f : Bool) (t : Transition) (s : Slot)
    (h : complete e f none s ≠ none) : complete e f t s = complete e f none s := by
  apply complete_known
  intro he; subst s; exact h rfl

theorem never_of_sk26 (e f : Bool) (hs : NeverHalts sk26)
    (m : Machine) (hm : compatible (p e f) m) : NeverHalts m := by
  have hn := halt_fill_never e f hs
  intro n
  rw [complete_of_compatible e f m hm]
  have he := run_agrees_on_prefix (complete e f none) (complete e f (m (5,true))) blank n (by
    intro k hk d hd
    symm
    apply fill_agrees
    intro he
    have hz := hn (k+1)
    simp [run, hd, rawStep, he] at hz)
  rw [← he]
  exact hn n

theorem cover_of_sk26 (e f : Bool) (N : Nat) (hs : NeverHalts sk26) :
    Cover (WeightedBound N) (p e f) := by
  apply Cover.leaf
  intro m hm k d hk hd
  have hz := never_of_sk26 e f hs m hm (k+1)
  rw [hk.2] at hz
  contradiction

#print axioms cover_of_sk26
#print axioms same_halting
#print axioms cover_transfer
end BB6.Agent46Raw13Coupled6Quotient
