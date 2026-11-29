import Box33SourceBridge
import Box33BinaryCounter

namespace BB6.Agent13.Box33D18V12SparseBinaryCounter

open BB6Coverage C9Pair
open BB6.Agent13.Box33BinaryCounter

abbrev Stream := C9Pair.Stream
abbrev Config := C9Pair.Config

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- true selects the residual with F0 -> B; false selects F0 -> A. -/
def step (variant : Bool) (c : Config) : Option Config :=
  match c.q, c.a with
  | .A, false => some (right .B true c)
  | .A, true  => some (left .D true c)
  | .B, false => some (left .C true c)
  | .B, true  => some (right .E true c)
  | .C, false => some (left .A false c)
  | .C, true  => some (left .D false c)
  | .D, false => some (right .E false c)
  | .D, true  => some (left .D false c)
  | .E, false => some (right .C true c)
  | .E, true  => some (right .F true c)
  | .F, false => some (right (if variant then .B else .A) true c)
  | .F, true  => none

def run (variant : Bool) : Nat → Config → Option Config
  | 0, c => some c
  | n + 1, c => (step variant c).bind (run variant n)

theorem run_add (variant : Bool) (n m : Nat) (c : Config) :
    run variant (n + m) c = (run variant n c).bind (run variant m) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    cases h : step variant c with
    | none => simp [run, h]
    | some c' => simp [run, h, ih]

inductive Digit where
  | zero
  | one
  | two
  | three
  deriving DecidableEq, Repr

def lo : Digit → Bool
  | .zero => false
  | .one => true
  | .two => false
  | .three => true

def hi : Digit → Bool
  | .zero => false
  | .one => false
  | .two => true
  | .three => true

def packetLen (variant : Bool) : Nat := if variant then 3 else 4

/-- A packets are ab0; B packets are 0ab0. -/
def packet (variant : Bool) (d : Digit) (s : Stream) : Stream :=
  if variant then
    push (lo d) (push (hi d) (push false s))
  else
    push false (push (lo d) (push (hi d) (push false s)))

def encode (variant : Bool) : List Digit → Stream
  | [] => zeros
  | d :: ds => packet variant d (encode variant ds)

def atF (variant : Bool) (k : Nat) (ds : List Digit) : Config :=
  ⟨.F, ones (packetLen variant * k + 1), false, encode variant ds⟩

def root (variant : Bool) (ds : List Digit) : Config := atF variant 0 ds

def blank : Config := ⟨.A, zeros, false, zeros⟩

theorem ones_split (m n : Nat) :
    ones (m + n) = rep true m (ones n) := by
  simp [ones, rep_add]

theorem encode_zeroes (variant : Bool) (k : Nat) (ds : List Digit) :
    encode variant (List.replicate k .zero ++ ds) =
      rep false (packetLen variant * k) (encode variant ds) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases variant <;>
      simp [encode, packet, lo, hi, packetLen, List.replicate_succ,
        List.cons_append, ih, rep_add, Nat.mul_succ, Nat.add_assoc]

/-- Clearing a leading run of ones in D shifts that run onto the right as blanks. -/
theorem clearD_n (variant : Bool) (n : Nat) (tail rightTape : Stream) :
    run variant n ⟨.D, rep true n tail, true, rightTape⟩ =
      some ⟨.D, tail, true, rep false n rightTape⟩ := by
  induction n generalizing tail rightTape with
  | zero => rfl
  | succ n ih =>
    rw [show Nat.succ n = 1 + n by omega, run_add]
    have hstep :
        run variant 1 ⟨.D, rep true (n + 1) tail, true, rightTape⟩ =
          some ⟨.D, rep true n tail, true, push false rightTape⟩ := by
      simp [run, step, left, rep]
    rw [hstep]
    simpa [rep_add] using ih tail (push false rightTape)

/-! ### Fixed return paths after the D-sweep -/

theorem baseA0 (m : Nat) (s : Stream) :
    run true 7
      ⟨.D, zeros, true,
        rep false m (push false (push true (push false (push false s))) )⟩ =
    some ⟨.F, ones 1, false,
      rep false m (push true (push false (push false s)))⟩ := by
  induction m with
  | zero => simp [run, step, left, right, zeros, ones, rep]
  | succ m => simp [run, step, left, right, zeros, ones, rep]

theorem baseA1 (m : Nat) (s : Stream) :
    run true 9
      ⟨.D, ones 2, true,
        rep false m (push true (push false (push false s)))⟩ =
    some ⟨.F, ones 1, false,
      rep false m (push false (push true (push false s)))⟩ := by
  induction m with
  | zero => simp [run, step, left, right, zeros, ones, rep]
  | succ m => simp [run, step, left, right, zeros, ones, rep]

theorem baseA2 (m : Nat) (s : Stream) :
    run true 7
      ⟨.D, zeros, true,
        rep false m (push false (push true (push true (push false (push false s)))) )⟩ =
    some ⟨.F, ones 1, false,
      rep false m (push true (push true (push false s)))⟩ := by
  induction m with
  | zero => simp [run, step, left, right, zeros, ones, rep]
  | succ m => simp [run, step, left, right, zeros, ones, rep]

theorem baseB0 (m : Nat) (s : Stream) :
    run false 7
      ⟨.D, zeros, true,
        rep false m (push false (push false (push true (push false (push false s)))) )⟩ =
    some ⟨.F, ones 1, false,
      rep false m (push false (push true (push false (push false s)))⟩ := by
  induction m with
  | zero => simp [run, step, left, right, zeros, ones, rep]
  | succ m => simp [run, step, left, right, zeros, ones, rep]

theorem baseB1 (m : Nat) (s : Stream) :
    run false 10
      ⟨.D, ones 3, true,
        rep false m (push true (push false (push false (push false s))) )⟩ =
    some ⟨.F, ones 1, false,
      rep false m (push false (push false (push true (push false s)))⟩ := by
  induction m with
  | zero => simp [run, step, left, right, zeros, ones, rep]
  | succ m => simp [run, step, left, right, zeros, ones, rep]

theorem baseB2 (m : Nat) (s : Stream) :
    run false 8
      ⟨.D, ones 1, true,
        rep false m (push false (push true (push true (push false (push false s)))) )⟩ =
    some ⟨.F, ones 1, false,
      rep false m (push false (push true (push true (push false s)))⟩ := by
  induction m with
  | zero => simp [run, step, left, right, zeros, ones, rep]
  | succ m => simp [run, step, left, right, zeros, ones, rep]

/-! ### Entry paths from F into the D sweep -/

theorem enterA0 (k : Nat) (ds : List Digit) :
    run true 3 (atF true k (.zero :: ds)) =
      some ⟨.D, ones (3 * k), true,
        push false (push true (push false (push false (encode true ds))))⟩ := by
  simp [run, step, atF, encode, packet, lo, hi, ones, rep, packetLen]

theorem enterA1 (k : Nat) (ds : List Digit) :
    run true 5 (atF true k (.one :: ds)) =
      some ⟨.D, ones (3 * k + 2), true,
        push true (push false (push false (encode true ds)) )⟩ := by
  simp [run, step, atF, encode, packet, lo, hi, ones, rep, packetLen]

theorem enterA2 (k : Nat) (ds : List Digit) :
    run true 3 (atF true k (.two :: ds)) =
      some ⟨.D, ones (3 * k), true,
        push false (push true (push true (push false (push false (encode true ds)))) )⟩ := by
  simp [run, step, atF, encode, packet, lo, hi, ones, rep, packetLen]

theorem carryA (k : Nat) (ds : List Digit) :
    run true 3 (atF true k (.three :: ds)) =
      some (atF true (k + 1) ds) := by
  simp [run, step, atF, encode, packet, lo, hi, ones, rep, packetLen]
  omega

theorem enterB0 (k : Nat) (ds : List Digit) :
    run false 5 (atF false k (.zero :: ds)) =
      some ⟨.D, ones (4 * k), true,
        push false (push false (push true (push false (push false (encode false ds)))) )⟩ := by
  simp [run, step, atF, encode, packet, lo, hi, ones, rep, packetLen]

theorem enterB1 (k : Nat) (ds : List Digit) :
    run false 6 (atF false k (.one :: ds)) =
      some ⟨.D, ones (4 * k + 3), true,
        push true (push false (push false (push false (encode false ds))) )⟩ := by
  simp [run, step, atF, encode, packet, lo, hi, ones, rep, packetLen]

theorem enterB2 (k : Nat) (ds : List Digit) :
    run false 4 (atF false k (.two :: ds)) =
      some ⟨.D, ones (4 * k + 1), true,
        push false (push true (push true (push false (push false (encode false ds)))) )⟩ := by
  simp [run, step, atF, encode, packet, lo, hi, ones, rep, packetLen]

theorem carryB (k : Nat) (ds : List Digit) :
    run false 4 (atF false k (.three :: ds)) =
      some (atF false (k + 1) ds) := by
  simp [run, step, atF, encode, packet, lo, hi, ones, rep, packetLen]
  omega

/-! ### The six return macros -/

theorem zeroReturnA (k : Nat) (ds : List Digit) :
    run true (3 * k + 10) (atF true k (.zero :: ds)) =
      some (atF true 0 (List.replicate k .zero ++ .one :: ds)) := by
  rw [show 3 * k + 10 = 3 + (3 * k + 7) by omega, run_add]
  rw [enterA0]
  rw [clearD_n true (3 * k) zeros
    (push false (push true (push false (push false (encode true ds))))]
  simpa [atF, encode_zeroes, packet, lo, hi, packetLen] using
    (baseA0 (3 * k) (encode true ds))

theorem oneReturnA (k : Nat) (ds : List Digit) :
    run true (3 * k + 14) (atF true k (.one :: ds)) =
      some (atF true 0 (List.replicate k .zero ++ .two :: ds)) := by
  rw [show 3 * k + 14 = 5 + (3 * k + 9) by omega, run_add]
  rw [enterA1]
  rw [ones_split (3 * k) 2]
  rw [clearD_n true (3 * k) (ones 2)
    (push true (push false (push false (encode true ds))))]
  simpa [atF, encode_zeroes, packet, lo, hi, packetLen] using
    (baseA1 (3 * k) (encode true ds))

theorem twoReturnA (k : Nat) (ds : List Digit) :
    run true (3 * k + 10) (atF true k (.two :: ds)) =
      some (atF true 0 (List.replicate k .zero ++ .three :: ds)) := by
  rw [show 3 * k + 10 = 3 + (3 * k + 7) by omega, run_add]
  rw [enterA2]
  rw [clearD_n true (3 * k) zeros
    (push false (push true (push true (push false (push false (encode true ds)))))]
  simpa [atF, encode_zeroes, packet, lo, hi, packetLen] using
    (baseA2 (3 * k) (encode true ds))

theorem zeroReturnB (k : Nat) (ds : List Digit) :
    run false (4 * k + 12) (atF false k (.zero :: ds)) =
      some (atF false 0 (List.replicate k .zero ++ .one :: ds)) := by
  rw [show 4 * k + 12 = 5 + (4 * k + 7) by omega, run_add]
  rw [enterB0]
  rw [clearD_n false (4 * k) zeros
    (push false (push false (push true (push false (push false (encode false ds)))))]
  simpa [atF, encode_zeroes, packet, lo, hi, packetLen] using
    (baseB0 (4 * k) (encode false ds))

theorem oneReturnB (k : Nat) (ds : List Digit) :
    run false (4 * k + 16) (atF false k (.one :: ds)) =
      some (atF false 0 (List.replicate k .zero ++ .two :: ds)) := by
  rw [show 4 * k + 16 = 6 + (4 * k + 10) by omega, run_add]
  rw [enterB1]
  rw [ones_split (4 * k) 3]
  rw [clearD_n false (4 * k) (ones 3)
    (push true (push false (push false (push false (encode false ds))))]
  simpa [atF, encode_zeroes, packet, lo, hi, packetLen] using
    (baseB1 (4 * k) (encode false ds))

theorem twoReturnB (k : Nat) (ds : List Digit) :
    run false (4 * k + 12) (atF false k (.two :: ds)) =
      some (atF false 0 (List.replicate k .zero ++ .three :: ds)) := by
  rw [show 4 * k + 12 = 4 + (4 * k + 8) by omega, run_add]
  rw [enterB2]
  rw [ones_split (4 * k) 1]
  rw [clearD_n false (4 * k) (ones 1)
    (push false (push true (push true (push false (push false (encode false ds)))))]
  simpa [atF, encode_zeroes, packet, lo, hi, packetLen] using
    (baseB2 (4 * k) (encode false ds))

/-! ### Every finite counter word returns to the F frontier -/

theorem walkA (k : Nat) (ds : List Digit) :
    ∃ n ds', 0 < n ∧ run true n (atF true k ds) = some (atF true 0 ds') := by
  induction ds generalizing k with
  | nil =>
    exact ⟨3 * k + 10, List.replicate k .zero ++ [.one], by omega,
      by simpa using zeroReturnA k []⟩
  | cons d ds ih =>
    cases d with
    | zero =>
      exact ⟨3 * k + 10, List.replicate k .zero ++ .one :: ds, by omega,
        zeroReturnA k ds⟩
    | one =>
      exact ⟨3 * k + 14, List.replicate k .zero ++ .two :: ds, by omega,
        oneReturnA k ds⟩
    | two =>
      exact ⟨3 * k + 10, List.replicate k .zero ++ .three :: ds, by omega,
        twoReturnA k ds⟩
    | three =>
      obtain ⟨n, ds', hn, hrun⟩ := ih (k + 1)
      refine ⟨3 + n, ds', by omega, ?_⟩
      rw [run_add, carryA]
      exact hrun

theorem walkB (k : Nat) (ds : List Digit) :
    ∃ n ds', 0 < n ∧ run false n (atF false k ds) = some (atF false 0 ds') := by
  induction ds generalizing k with
  | nil =>
    exact ⟨4 * k + 12, List.replicate k .zero ++ [.one], by omega,
      by simpa using zeroReturnB k []⟩
  | cons d ds ih =>
    cases d with
    | zero =>
      exact ⟨4 * k + 12, List.replicate k .zero ++ .one :: ds, by omega,
        zeroReturnB k ds⟩
    | one =>
      exact ⟨4 * k + 16, List.replicate k .zero ++ .two :: ds, by omega,
        oneReturnB k ds⟩
    | two =>
      exact ⟨4 * k + 12, List.replicate k .zero ++ .three :: ds, by omega,
        twoReturnB k ds⟩
    | three =>
      obtain ⟨n, ds', hn, hrun⟩ := ih (k + 1)
      refine ⟨4 + n, ds', by omega, ?_⟩
      rw [run_add, carryB]
      exact hrun

theorem progress (variant : Bool) (ds : List Digit) :
    ∃ n ds', 0 < n ∧ run variant n (root variant ds) = some (root variant ds') := by
  cases variant with
  | false =>
    obtain ⟨n, ds', hn, hrun⟩ := walkB 0 ds
    exact ⟨n, ds', hn, by simpa [root] using hrun⟩
  | true =>
    obtain ⟨n, ds', hn, hrun⟩ := walkA 0 ds
    exact ⟨n, ds', hn, by simpa [root] using hrun⟩

theorem never_root (variant : Bool) (n : Nat) (ds : List Digit) :
    run variant n (root variant ds) ≠ none := by
  induction n using Nat.strongRecOn generalizing ds with
  | ind n ih =>
    intro h
    obtain ⟨k, ds', hk, hrun⟩ := progress variant ds
    by_cases hnk : n ≤ k
    · have hdecomp : n + (k - n) = k := by omega
      rw [← hdecomp, run_add, h] at hrun
      simp at hrun
    · have hkn : k < n := by omega
      have hdecomp : k + (n - k) = n := by omega
      rw [← hdecomp, run_add, hrun] at h
      simp only [Option.bind_some] at h
      exact ih (n - k) (by omega) ds' h

theorem enter_blank (variant : Bool) :
    run variant 13 blank = some (root variant []) := by
  cases variant <;>
    simp [run, step, blank, root, atF, encode, packet, lo, hi,
      packetLen, ones, rep, zeros]

theorem never_blank (variant : Bool) (n : Nat) :
    run variant n blank ≠ none := by
  intro h
  have hentry := enter_blank variant
  by_cases hle : n ≤ 13
  · have hdecomp : n + (13 - n) = 13 := by omega
    rw [← hdecomp, run_add, h] at hentry
    simp at hentry
  · have hge : 13 ≤ n := by omega
    have hdecomp : 13 + (n - 13) = n := by omega
    rw [← hdecomp, run_add, hentry] at h
    simp only [Option.bind_some] at h
    exact never_root variant (n - 13) [] h

/-! ### Exact BB(6) source-table connection -/

def table (variant : Bool) : BB6Coverage.Machine
  | (0, false) => some ⟨true, true, 1⟩
  | (0, true)  => some ⟨true, false, 3⟩
  | (1, false) => some ⟨true, false, 2⟩
  | (1, true)  => some ⟨true, true, 4⟩
  | (2, false) => some ⟨false, false, 0⟩
  | (2, true)  => some ⟨false, false, 3⟩
  | (3, false) => some ⟨false, true, 4⟩
  | (3, true)  => some ⟨false, false, 3⟩
  | (4, false) => some ⟨true, true, 2⟩
  | (4, true)  => some ⟨true, true, 5⟩
  | (5, false) => some ⟨true, true, if variant then 1 else 0⟩
  | (5, true)  => none
  | _ => none

def partialTable (variant : Bool) : BB6Coverage.PartialMachine :=
  fun s => some (table variant s)

abbrev project := Box33Source.project false

theorem project_step (variant : Bool) (z : BB6Coverage.Config) :
    (rawStep (table variant) z).map project = step variant (project z) := by
  rcases z with ⟨s, h, t⟩
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases hb : t h <;> cases variant <;>
      simp only [rawStep, readSlot, table, hb, Option.map_some, Option.map_none]
  all_goals
    simp only [project, Box33Source.project_applyMove]
    simp [step, Box33Source.project, Box33Source.q, Box33Source.perm, hb] <;> rfl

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

theorem compatible_never_A (m : BB6Coverage.Machine)
    (hm : BB6Coverage.compatible (partialTable true) m) :
    BB6Coverage.NeverHalts m :=
  compatible_never true m hm

theorem compatible_never_B (m : BB6Coverage.Machine)
    (hm : BB6Coverage.compatible (partialTable false) m) :
    BB6Coverage.NeverHalts m :=
  compatible_never false m hm

#print axioms compatible_never_A
#print axioms compatible_never_B

end BB6.Agent13.Box33D18V12SparseBinaryCounter
