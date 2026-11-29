import Counter6Section
import RosterWeighted
import ProofRosterReduction

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Counter6
open V Q

def qOfFin (q : Fin 6) : Q := match q.val with
  | 0 => A | 1 => B | 2 => C | 3 => D | 4 => E | _ => F

def finQ : Q → Fin 6
  | A => 0 | B => 1 | C => 2 | D => 3 | E => 4 | F => 5

@[simp] theorem qOfFin_finQ (q : Q) : qOfFin (finQ q) = q := by cases q <;> rfl

def sourceMachine (v : V) : BB6Coverage.Machine := fun (q,b) =>
  (table v (qOfFin q) b).map fun (w,d,t) => ⟨w,d,finQ t⟩

def streamify (c : BB6Coverage.Config) : Cfg :=
  ⟨qOfFin c.state, fun n => c.tape (c.head - (Int.ofNat n+1)), fun n => c.tape (c.head + Int.ofNat n)⟩

theorem streamify_move (c : BB6Coverage.Config) (w d : Bool) (q : Q) :
    streamify (BB6Coverage.applyMove c ⟨w,d,finQ q⟩) =
      (if d then ⟨q,push w (streamify c).l,pop (streamify c).r⟩
       else ⟨q,pop (streamify c).l,push ((streamify c).l 0) (push w (pop (streamify c).r))⟩) := by
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals unfold streamify BB6Coverage.applyMove
  all_goals simp only [Bool.false_eq_true, ↓reduceIte, qOfFin_finQ]
  all_goals congr 1
  all_goals funext n
  all_goals cases n with
  | zero => simp [push,pop,show c.head + -1 + 1 = c.head by omega,show c.head + 1 ≠ c.head by omega] <;> try (split <;> try omega) <;> first | (intro h; omega) | omega | (congr 1 <;> omega)
  | succ n => cases n <;> simp [push,pop,show c.head + -1 + 1 = c.head by omega,show c.head + 1 ≠ c.head by omega] <;> try (split <;> try omega) <;> first | (intro h; omega) | omega | (congr 1 <;> omega)


theorem step_commute (v : V) (c : BB6Coverage.Config) :
    (BB6Coverage.rawStep (sourceMachine v) c).map streamify = step v (streamify c) := by
  unfold BB6Coverage.rawStep sourceMachine BB6Coverage.readSlot step
  change (((table v (qOfFin c.state) (c.tape c.head)).map fun (w,d,t) => (⟨w,d,finQ t⟩ : BB6Coverage.Move)).map (BB6Coverage.applyMove c)).map streamify = _
  have hr : (streamify c).r 0 = c.tape c.head := by simp [streamify]
  rw [hr,show (streamify c).q = qOfFin c.state from rfl]
  cases h : table v (qOfFin c.state) (c.tape c.head) with
  | none => rfl
  | some mv =>
    rcases mv with ⟨w,d,q⟩
    cases d
    · exact congrArg some (streamify_move c w false q)
    · exact congrArg some (streamify_move c w true q)

theorem run_commute (v : V) (n : Nat) (c : BB6Coverage.Config) :
    (BB6Coverage.run (sourceMachine v) n c).map streamify = run v n (streamify c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BB6Coverage.run,run_add,←ih]
    cases h : BB6Coverage.run (sourceMachine v) n c with
    | none => rfl
    | some c' =>
      have he : run v 1 (streamify c') = step v (streamify c') := by
        simp [run]
      simpa only [Option.bind_some, Option.map_some,he] using step_commute v c'

theorem halts_iff (v : V) (n : Nat) : BB6Coverage.HaltsAfter (sourceMachine v) n ↔ Halts v n root := by
  have h₁ := run_commute v n BB6Coverage.blank
  have h₂ := run_commute v (n+1) BB6Coverage.blank
  change _ = run v n root at h₁
  change _ = run v (n+1) root at h₂
  unfold BB6Coverage.HaltsAfter Halts
  rw [←h₁,←h₂]
  cases BB6Coverage.run (sourceMachine v) n BB6Coverage.blank <;>
    cases BB6Coverage.run (sourceMachine v) (n+1) BB6Coverage.blank <;> simp

theorem transfer_any_section (v w : V) (n : Nat) (h : Hub)
    (hh : Halts v n (encode h)) : ∃ m, Halts w m (encode h) := by
  induction n using Nat.strongRecOn generalizing h with
  | ind n ih =>
    cases hs : next h with
    | none => exact ⟨cost w h, section_none w h hs⟩
    | some h' =>
      obtain ⟨hle,hn⟩ := halts_after_prefix hh (section_some v h h' hs)
      have hp := cost_pos v h
      obtain ⟨m,hm⟩ := ih (n-cost v h) (by omega) h' hn
      exact ⟨cost w h+m, halts_prepend hm (section_some w h h' hs)⟩

theorem transfer_any_root (v w : V) (n : Nat) (hh : Halts v n root) : ∃ m, Halts w m root := by
  obtain ⟨_, hn⟩ := halts_after_prefix hh (root2Reach v)
  obtain ⟨m,hm⟩ := transfer_any_section v w (n-prefixCost v) root2 hn
  exact ⟨prefixCost w+m, halts_prepend hm (root2Reach w)⟩

theorem halting_equiv (v w : V) :
    (∃ n, BB6Coverage.HaltsAfter (sourceMachine v) n) ↔
    (∃ n, BB6Coverage.HaltsAfter (sourceMachine w) n) := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨m,hm⟩ := transfer_any_root v w n ((halts_iff v n).mp h)
    exact ⟨m,(halts_iff w m).mpr hm⟩
  · rintro ⟨n,h⟩
    obtain ⟨m,hm⟩ := transfer_any_root w v n ((halts_iff w n).mp h)
    exact ⟨m,(halts_iff v m).mpr hm⟩

open BB6.Agent13BlankDelay
open BB6.CoverageAdapter
open BB6.RosterMerge (literal)

def literalString : V → String
  | v0 => "1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC"
  | v1 => "1RB1RA_0RC1RC_1RD0LF_0LE1LE_1RA1LD_---0LC"
  | v2 => "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF"
  | v3 => "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA0LB_1LD0LF"
  | v4 => "1RB0RD_0RC1RF_1RD---_0LE1LE_1RA1LD_1RD0LF"
  | v5 => "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA1LD_1RD0LF"
  | v6 => "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA0LB_1LD0LF"
  | v7 => "1RB0RD_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC"
  | v8 => "1RB0RD_0RC1RF_1RD---_0LE1LE_1RA1LD_1LD0LF"
  | v9 => "1RB0RD_0RC1RF_1LD---_0LE1LE_1RA1LD_1LD0LF"
  | v10 => "1RB1RA_0RC1RF_1LD---_0LE1LE_1RA1LD_1RD0LF"
  | v11 => "1RB1RA_0RC1RF_1RD---_0LE1LE_1RA1LD_1RD0LF"
  | v12 => "1RB1RA_0RC1RF_1RD---_0LE1LE_1RA1LD_1LD0LF"
  | v13 => "1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA1LD_---0LC"
  | v14 => "1RB0RD_0RC1RC_1RD0LF_0LE1LE_1RA1LD_---0LC"
  | v15 => "1RB0RD_0RC1RC_1LD0LF_0LE1LE_1RA1LD_---0LC"

def variants : List V := [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]

def literals : List String := variants.map literalString

theorem source_literal (v : V) : sourceMachine v = toAgent8Machine (literal (literalString v)) := by
  funext slot
  rcases slot with ⟨q,b⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> cases v <;> decide

theorem zero_delays (v : V) : delays (zeroNext (sourceMachine v)) 0 = [0] := by
  cases v <;> decide

theorem weighted_iff (B : Nat) (v : V) : WeightedBound B (sourceMachine v) ↔ Bounded B v := by
  constructor
  · intro h n hn
    simpa using h n 0 ((halts_iff v n).mpr hn) (by rw [zero_delays]; simp)
  · intro h k d hk hd
    rw [zero_delays] at hd
    have he : d=0 := by simpa using hd
    subst d
    simpa using h k ((halts_iff v k).mp hk)

theorem weighted_transfer (B : Nat) (v : V)
    (h : WeightedBound B (toAgent8Machine (literal (literalString v7)))) :
    WeightedBound B (toAgent8Machine (literal (literalString v))) := by
  rw [← source_literal] at h ⊢
  exact (weighted_iff B v).mpr (whole_group_bound B ((weighted_iff B v7).mp h) v)

def weightedP (B : Nat) (s : String) : Prop := WeightedBound B (toAgent8Machine (literal s))

def groupReduction : BB6.ProofRosterReduction.GroupReduction weightedP where
  original := literals
  selected := [literalString v7]
  sound := by
    intro B h s hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    exact weighted_transfer B v (h _ (by simp))

theorem h075HaltingEquivalence (v w : V) :
    (∃ n, BB6Coverage.HaltsAfter (toAgent8Machine (literal (literalString v))) n) ↔
    (∃ n, BB6Coverage.HaltsAfter (toAgent8Machine (literal (literalString w))) n) := by
  rw [← source_literal, ← source_literal]
  exact halting_equiv v w

#print axioms weighted_transfer
#print axioms groupReduction
#print axioms h075HaltingEquivalence
end Counter6
