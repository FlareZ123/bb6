import H1142Section

set_option maxHeartbeats 0
namespace BB6.Agent6H1142
open BB6Coverage BB6Coverage.Agent31Pump

/-- A finite zero run commutes with another zero. -/
theorem zeros_move (n : Nat) (v : List Bool) :
    List.replicate n false ++ false::v = false::(List.replicate n false ++ v) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using congrArg (List.cons false) ih

/-- An arbitrary C1 run erases exactly one bit per transition. -/
theorem cFinish_run (n : Nat) (u v : List Bool) :
    cFinish (List.replicate n true ++ false::u) v =
      ⟨n,cfg 2 (false::u) (List.replicate n false ++ v)⟩ := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, cFinish, ih, tick]
    congr 1
    · omega
    · congr 1
      exact zeros_move n v

/-- From the three-zero right barrier, one section consumes a positive
    left run of ones and stops at the preceding zero. -/
theorem section_leftRun (n : Nat) (u v : List Bool) :
    nextSection (cfg 2 (false::true::(List.replicate n true ++ false::u))
      (false::false::false::v)) =
    ⟨n+10,cfg 2 (false::u)
      (false::false::false::(List.replicate n false ++ true::false::v))⟩ := by
  simp [nextSection, dScan, eScan, cFinish, tick, cFinish_run]
  constructor
  · omega
  · simp only [zeros_move]

theorem run_leftRun (n : Nat) (u v : List Bool) :
    run0 p (n+10) (cfg 2 (false::true::(List.replicate n true ++ false::u))
      (false::false::false::v)) =
    some (cfg 2 (false::u)
      (false::false::false::(List.replicate n false ++ true::false::v))) := by
  have h := (section_cert (cfg 2 (false::true::(List.replicate n true ++ false::u))
    (false::false::false::v)) ⟨rfl,rfl⟩).1
  rw [section_leftRun] at h
  exact h

/-- Each entry encodes a nonempty run of n+1 ones, then a single zero.
    The list is nearest-first. The final zero is an actual represented cell. -/
def leftRuns : List Nat → List Bool → List Bool
  | [], u => u
  | n::ns, u => true::(List.replicate n true ++ false::leftRuns ns u)

/-- The transformed payload, behind the invariant leading three zeros. -/
def sweepPayload : List Nat → List Bool → List Bool
  | [], v => v
  | n::ns, v => sweepPayload ns (List.replicate n false ++ true::false::v)

def sweepCost : List Nat → Nat
  | [] => 0
  | n::ns => (n+10) + sweepCost ns

/-- The primitive clock and both stacks after arbitrarily many leftward
    C0 sections, independent of the untouched outer stacks u and v. -/
theorem run_leftRuns (ns : List Nat) (u v : List Bool) :
    run0 p (sweepCost ns) (cfg 2 (false::leftRuns ns u)
      (false::false::false::v)) =
    some (cfg 2 (false::u)
      (false::false::false::sweepPayload ns v)) := by
  induction ns generalizing v with
  | nil => rfl
  | cons n ns ih =>
    exact join0 (run_leftRun n (leftRuns ns u) v)
      (ih (List.replicate n false ++ true::false::v))

#print axioms section_leftRun
#print axioms run_leftRun
#print axioms run_leftRuns
end BB6.Agent6H1142
