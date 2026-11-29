import Box33SourceBridge
import Box33BinaryCounter

namespace BB6.Agent13.Box33D18V12FrontierCounter

open BB6Coverage C9Pair
open BB6.Agent13.Box33BinaryCounter (zeros rep ones)
abbrev Config := C9Pair.Config

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The two remaining F1-halt tables in the D18/V12 cylinder.
    variant=false uses E1 = 1LD; variant=true uses E1 = 1LC. -/
def step (variant : Bool) (c : Config) : Option Config :=
  match c.q, c.a with
  | .A, false => some (right .B true c)
  | .A, true => some (right .F true c)
  | .B, false => some (left .C true c)
  | .B, true => some (left .E false c)
  | .C, false => some (left .A false c)
  | .C, true => some (left .D false c)
  | .D, false => some (right .E false c)
  | .D, true => some (left .D false c)
  | .E, false => some (right .C true c)
  | .E, true => some (left (if variant then .C else .D) true c)
  | .F, false => some (right .A true c)
  | .F, true => none

def run (variant : Bool) : Nat → Config → Option Config
  | 0, c => some c
  | n+1, c => (step variant c).bind (run variant n)

theorem run_add (variant : Bool) (m n : Nat) (c : Config) :
    run variant (m+n) c = (run variant m c).bind (run variant n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases h : step variant c <;> simp [ih]

theorem rep_succ (b : Bool) (n : Nat) (s : Stream) :
    rep b (n+1) s = push b (rep b n s) := rfl

def pair (a b : Bool) (s : Stream) : Stream := push a (push b s)

inductive Digit where
  | zero | one | two
  deriving DecidableEq, Repr

/-- Ternary digits are encoded least-significant first by 00, 01, 10.
    The unused pair 11 is precisely the F1 halting case. -/
def encode : List Digit → Stream
  | [] => zeros
  | .zero :: ds => pair false false (encode ds)
  | .one :: ds => pair false true (encode ds)
  | .two :: ds => pair true false (encode ds)

theorem encode_zeroes (k : Nat) (ds : List Digit) :
    encode (List.replicate k .zero ++ ds) = rep false (2*k) (encode ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, encode, ih]
    rw [show 2*(k+1) = 2*k+2 by omega]
    rfl

/-- atF k ds is the carry configuration: F scans blank, with an odd
    unary run of ones to its left and the finite ternary counter to its right. -/
def atF (k : Nat) (ds : List Digit) : Config :=
  ⟨.F, ones (2*k+1), false, encode ds⟩

def root (ds : List Digit) : Config := atF 0 ds

/-- Two D1 sweeps erase two cells of the unary run and push two blanks
    onto the right stack. -/
theorem clearD_pair (variant : Bool) (n : Nat) (r : Stream) :
    run variant 2 ⟨.D, ones (n+2), true, r⟩ =
      some ⟨.D, ones n, true, rep false 2 r⟩ := by
  rw [show n+2 = (n+1)+1 by omega]
  simp [run, step, left, Box33BinaryCounter.ones_succ, rep]

/-- The zero-length D sweep needs the first right cell to be blank. -/
theorem clearD_zero (variant : Bool) (r : Stream) (hr : r 0 = false) :
    run variant 5 ⟨.D, ones 0, true, r⟩ =
      some ⟨.F, ones 1, false, pop r⟩ := by
  simp [run, step, left, right, zeros, ones, rep, hr]

/-- A one-cell D sweep is independent of the remaining right tape. -/
theorem clearD_one (variant : Bool) (r : Stream) :
    run variant 6 ⟨.D, ones 1, true, r⟩ =
      some ⟨.F, ones 1, false, r⟩ := by
  simp [run, step, left, right, zeros, ones, rep]

/-- Even D sweeps, with the only boundary condition needed at length zero. -/
theorem clearD_even (variant : Bool) (k : Nat) (r : Stream)
    (hr : r 0 = false) :
    run variant (2*k+5) ⟨.D, ones (2*k), true, r⟩ =
      some ⟨.F, ones 1, false, pop (rep false (2*k) r)⟩ := by
  induction k generalizing r hr with
  | zero =>
    simpa [rep] using clearD_zero variant r hr
  | succ k ih =>
    rw [show 2*(k+1)+5 = 2+(2*k+5) by omega, run_add]
    rw [show 2*(k+1) = 2*k+2 by omega]
    rw [clearD_pair variant (2*k) r, Option.bind_some]
    have hr' : (rep false 2 r) 0 = false := by simp [rep]
    rw [ih (rep false 2 r) hr']
    rw [← Box33BinaryCounter.rep_add false (2*k) 2 r]
    rw [show 2*k+2 = 2*(k+1) by omega]

/-- Odd D sweeps; no condition on the untouched right suffix is required. -/
theorem clearD_odd (variant : Bool) (k : Nat) (r : Stream) :
    run variant (2*k+6) ⟨.D, ones (2*k+1), true, r⟩ =
      some ⟨.F, ones 1, false, pop (rep false (2*k+1) r)⟩ := by
  induction k generalizing r with
  | zero =>
    simpa [rep] using clearD_one variant r
  | succ k ih =>
    rw [show 2*(k+1)+6 = 2+(2*k+6) by omega, run_add]
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega]
    rw [clearD_pair variant (2*k+1) r, Option.bind_some]
    rw [ih (rep false 2 r)]
    rw [← Box33BinaryCounter.rep_add false (2*k+1) 2 r]
    rw [show 2*k+1+2 = 2*(k+1)+1 by omega]

/-- The first four steps of the zero-digit branch reach the D sweep. -/
theorem enterZero (variant : Bool) (k : Nat) (ds : List Digit) :
    run variant 4 (atF k (.zero :: ds)) =
      some ⟨.D, ones (2*k+1), true,
        push false (push true (encode ds))⟩ := by
  simp [run, step, right, left, atF, encode, pair,
    Box33BinaryCounter.ones_succ, rep]

/-- E1=1LD: the one-digit branch enters D directly. -/
theorem enterOneLeft (k : Nat) (ds : List Digit) :
    run false 4 (atF k (.one :: ds)) =
      some ⟨.D, ones (2*k+1), true,
        push true (push false (encode ds))⟩ := by
  simp [run, step, right, left, atF, encode, pair,
    Box33BinaryCounter.ones_succ, rep]

/-- E1=1LC: the one-digit branch first crosses C1, shortening the
    unary run by one cell before entering D. -/
theorem enterOneRight (k : Nat) (ds : List Digit) :
    run true 5 (atF k (.one :: ds)) =
      some ⟨.D, ones (2*k), true,
        push false (push true (push false (encode ds)))⟩ := by
  simp [run, step, right, left, atF, encode, pair,
    Box33BinaryCounter.ones_succ, rep]

/-- A leading ternary two is consumed and increases the unary carry depth. -/
theorem carry (variant : Bool) (k : Nat) (ds : List Digit) :
    run variant 2 (atF k (.two :: ds)) =
      some (atF (k+1) ds) := by
  unfold atF
  rw [show 2*(k+1) = 2*k+2 by omega]
  simp [run, step, right, encode, pair,
    Box33BinaryCounter.ones_succ, rep]

/-- Increment a zero digit. The k pending carry cells are emitted as k
    leading zero digits before the incremented digit. -/
theorem zeroReturn (variant : Bool) (k : Nat) (ds : List Digit) :
    run variant (2*k+10) (atF k (.zero :: ds)) =
      some (root (List.replicate k .zero ++ .one :: ds)) := by
  rw [show 2*k+10 = 4+(2*k+6) by omega, run_add,
      enterZero, Option.bind_some, clearD_odd]
  simp only [root, atF, rep_succ, pop_push]
  rw [encode_zeroes]
  rfl

/-- Increment a ternary one. The two E1 choices have distinct entry
    paths but converge to the same normalized counter configuration. -/
theorem oneReturnLeft (k : Nat) (ds : List Digit) :
    run false (2*k+10) (atF k (.one :: ds)) =
      some (root (List.replicate k .zero ++ .two :: ds)) := by
  rw [show 2*k+10 = 4+(2*k+6) by omega, run_add,
      enterOneLeft, Option.bind_some, clearD_odd]
  simp only [root, atF, rep_succ, pop_push]
  rw [encode_zeroes]
  rfl

theorem pop_rep_false_push (n : Nat) (s : Stream) :
    pop (rep false n (push false s)) = rep false n s := by
  have h : rep false n (push false s) = rep false (n+1) s := by
    calc
      rep false n (push false s) = rep false n (rep false 1 s) := rfl
      _ = rep false (n+1) s := (Box33BinaryCounter.rep_add false n 1 s).symm
  rw [h]
  simp [rep]

theorem oneReturnRight (k : Nat) (ds : List Digit) :
    run true (2*k+10) (atF k (.one :: ds)) =
      some (root (List.replicate k .zero ++ .two :: ds)) := by
  rw [show 2*k+10 = 5+(2*k+5) by omega, run_add,
      enterOneRight, Option.bind_some]
  have hr : (push false (push true (push false (encode ds)))) 0 = false := rfl
  rw [clearD_even true k (push false (push true (push false (encode ds))) ) hr]
  rw [pop_rep_false_push]
  simp only [root, atF]
  rw [encode_zeroes]
  rfl

theorem oneReturn (variant : Bool) (k : Nat) (ds : List Digit) :
    run variant (2*k+10) (atF k (.one :: ds)) =
      some (root (List.replicate k .zero ++ .two :: ds)) := by
  cases variant with
  | false => exact oneReturnLeft k ds
  | true => exact oneReturnRight k ds

/-- Every finite ternary counter configuration makes positive progress
    back to the normalized root form. -/
theorem walk (variant : Bool) (ds : List Digit) (k : Nat) :
    ∃ n ds', 0 < n ∧ run variant n (atF k ds) = some (root ds') := by
  induction ds generalizing k with
  | nil =>
    refine ⟨2*k+10, List.replicate k .zero ++ [.one], by omega, ?_⟩
    have h : atF k [.zero] = atF k [] := by
      simp [atF, encode, pair, Box33BinaryCounter.zero_push]
    rw [← h]
    exact zeroReturn variant k []
  | cons d ds ih =>
    cases d with
    | zero =>
      exact ⟨2*k+10, List.replicate k .zero ++ .one :: ds,
        by omega, zeroReturn variant k ds⟩
    | one =>
      exact ⟨2*k+10, List.replicate k .zero ++ .two :: ds,
        by omega, oneReturn variant k ds⟩
    | two =>
      obtain ⟨n, ds', hn, hr⟩ := ih (k+1)
      refine ⟨2+n, ds', by omega, ?_⟩
      rw [run_add, carry, Option.bind_some, hr]

theorem never_root (variant : Bool) (n : Nat) (ds : List Digit) :
    run variant n (root ds) ≠ none := by
  induction n using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    intro h
    obtain ⟨k, ds', hk, hr⟩ := walk variant ds 0
    have hr' : run variant k (root ds) = some (root ds') := by
      simpa [root] using hr
    by_cases hnk : n ≤ k
    · rw [show k=n+(k-n) by omega, run_add, h] at hr'
      contradiction
    · rw [show n=k+(n-k) by omega, run_add, hr', Option.bind_some] at h
      exact ih (n-k) (by omega) ds' h

def blank : Config := ⟨.A, zeros, false, zeros⟩

theorem entry (variant : Bool) :
    run variant 11 blank = some (root []) := by
  cases variant <;>
    simp [run, step, right, left, blank, root, atF, encode,
      zeros, ones, rep]

theorem never_blank (variant : Bool) (n : Nat) :
    run variant n blank ≠ none := by
  intro h
  by_cases hn : n ≤ 11
  · have he : n+(11-n) = 11 := by omega
    have hh := entry variant
    rw [← he, run_add, h] at hh
    contradiction
  · have he : 11+(n-11) = n := by omega
    rw [← he, run_add, entry variant, Option.bind_some] at h
    exact never_root variant (n-11) [] h

/-- The original six-state tables represented by the two variants. -/
def table (variant : Bool) : BB6Coverage.Machine :=
  fun s =>
    match s with
    | (0,false) => some ⟨true,true,1⟩
    | (0,true)  => some ⟨true,true,5⟩
    | (1,false) => some ⟨true,false,2⟩
    | (1,true)  => some ⟨false,false,4⟩
    | (2,false) => some ⟨false,false,0⟩
    | (2,true)  => some ⟨false,false,3⟩
    | (3,false) => some ⟨false,true,4⟩
    | (3,true)  => some ⟨false,false,3⟩
    | (4,false) => some ⟨true,true,2⟩
    | (4,true)  => some ⟨true,false,if variant then 2 else 3⟩
    | (5,false) => some ⟨true,true,0⟩
    | (5,true)  => none
    | _ => none

def partialTable (variant : Bool) : BB6Coverage.PartialMachine :=
  fun s => some (table variant s)

abbrev project := Box33Source.project false

theorem project_step (variant : Bool) (z : BB6Coverage.Config) :
    (rawStep (table variant) z).map project = step variant (project z) := by
  rcases z with ⟨s,h,t⟩
  have hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    cases hb : t h <;> cases variant <;>
      simp only [rawStep,readSlot,table,hb,Option.map_some,Option.map_none]
  all_goals
    simp only [project,Box33Source.project_applyMove]
    simp [step,Box33Source.project,Box33Source.q,Box33Source.perm,hb] <;> rfl

theorem project_run (variant : Bool) (n : Nat) (z : BB6Coverage.Config) :
    (BB6Coverage.run (table variant) n z).map project = run variant n (project z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add variant n 1, ← ih]
    simp only [BB6Coverage.run]
    cases h : BB6Coverage.run (table variant) n z with
    | none => rfl
    | some c =>
      simp only [Option.bind_some, Option.map_some]
      rw [project_step]
      simp [run]

theorem compatible_never (variant : Bool) (m : BB6Coverage.Machine)
    (hm : BB6Coverage.compatible (partialTable variant) m) :
    BB6Coverage.NeverHalts m := by
  have he : m = table variant := funext fun s => hm s _ rfl
  rw [he]
  intro n
  have h := project_run variant n BB6Coverage.blank
  have hblank : project BB6Coverage.blank = blank := rfl
  rw [hblank] at h
  cases hr : BB6Coverage.run (table variant) n BB6Coverage.blank with
  | none => exact False.elim (never_blank variant n (by simpa [hr] using h.symm))
  | some c => rfl

#print axioms compatible_never
end BB6.Agent13.Box33D18V12FrontierCounter
