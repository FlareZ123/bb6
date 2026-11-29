import RootZeroRefinement

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent45Raw0FARPaths

open BB6Coverage
open BB6.Agent31FourHoleFrontier
open BB6.Agent13BlankDelay
open BB6.Agent47RootZero
open BB6.Agent50TNFPilot

/-!
These are the exact first-hole paths to the two historical Raw0 one-hole
descendants. The n parameter is the number of ordinary transitions already
executed when the next unassigned slot is queried.
-/

def knownConfig (p : PartialMachine) (n : Nat) : Config :=
  (knownRun p n).getD blank

theorem knownRun_getD (p : PartialMachine) (n : Nat)
    (h : (knownRun p n).isSome = true) :
    knownRun p n = some (knownConfig p n) := by
  cases hrun : knownRun p n with
  | none => simp [hrun] at h
  | some c => simp [knownConfig, hrun]

def stepAt (p : PartialMachine) (n : Nat) (mv : Move) : PartialMachine :=
  refine p (readSlot (knownConfig p n)) (some mv)

theorem stepAt_path {p : PartialMachine} (hp : RawRootPath p)
    (n : Nat) (mv : Move)
    (hRun : (knownRun p n).isSome = true)
    (hHole : p (readSlot (knownConfig p n)) = none) :
    RawRootPath (stepAt p n mv) := by
  exact RawRootPath.step hp (knownRun_getD p n hRun) hHole

/-! F344: 1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF -/

def f344_a1 : Move := ⟨false, true, (2 : Fin 6)⟩
def f344_c0 : Move := ⟨true, false, (3 : Fin 6)⟩
def f344_d0 : Move := ⟨true, false, (4 : Fin 6)⟩
def f344_e0 : Move := ⟨true, true, (5 : Fin 6)⟩
def f344_f1 : Move := ⟨false, true, (5 : Fin 6)⟩
def f344_f0 : Move := ⟨true, true, (0 : Fin 6)⟩
def f344_e1 : Move := ⟨false, false, (1 : Fin 6)⟩
def f344_c1 : Move := ⟨false, true, (1 : Fin 6)⟩
def f344_b1 : Move := ⟨false, false, (2 : Fin 6)⟩

def f344_p1 : PartialMachine := raw0Child f344_a1
theorem f344_path1 : RawRootPath f344_p1 := raw0Child_path f344_a1

def f344_p2 : PartialMachine := stepAt f344_p1 3 f344_c0
theorem f344_run3 : (knownRun f344_p1 3).isSome = true := by decide
theorem f344_hole3 : f344_p1 (readSlot (knownConfig f344_p1 3)) = none := by decide
theorem f344_path2 : RawRootPath f344_p2 :=
  stepAt_path f344_path1 3 f344_c0 f344_run3 f344_hole3

def f344_p3 : PartialMachine := stepAt f344_p2 4 f344_d0
theorem f344_run4 : (knownRun f344_p2 4).isSome = true := by decide
theorem f344_hole4 : f344_p2 (readSlot (knownConfig f344_p2 4)) = none := by decide
theorem f344_path3 : RawRootPath f344_p3 :=
  stepAt_path f344_path2 4 f344_d0 f344_run4 f344_hole4

def f344_p4 : PartialMachine := stepAt f344_p3 5 f344_e0
theorem f344_run5 : (knownRun f344_p3 5).isSome = true := by decide
theorem f344_hole5 : f344_p3 (readSlot (knownConfig f344_p3 5)) = none := by decide
theorem f344_path4 : RawRootPath f344_p4 :=
  stepAt_path f344_path3 5 f344_e0 f344_run5 f344_hole5

def f344_p5 : PartialMachine := stepAt f344_p4 6 f344_f1
theorem f344_run6 : (knownRun f344_p4 6).isSome = true := by decide
theorem f344_hole6 : f344_p4 (readSlot (knownConfig f344_p4 6)) = none := by decide
theorem f344_path5 : RawRootPath f344_p5 :=
  stepAt_path f344_path4 6 f344_f1 f344_run6 f344_hole6

def f344_p6 : PartialMachine := stepAt f344_p5 8 f344_f0
theorem f344_run8 : (knownRun f344_p5 8).isSome = true := by decide
theorem f344_hole8 : f344_p5 (readSlot (knownConfig f344_p5 8)) = none := by decide
theorem f344_path6 : RawRootPath f344_p6 :=
  stepAt_path f344_path5 8 f344_f0 f344_run8 f344_hole8

def f344_p7 : PartialMachine := stepAt f344_p6 14 f344_e1
theorem f344_run14 : (knownRun f344_p6 14).isSome = true := by decide
theorem f344_hole14 : f344_p6 (readSlot (knownConfig f344_p6 14)) = none := by decide
theorem f344_path7 : RawRootPath f344_p7 :=
  stepAt_path f344_path6 14 f344_e1 f344_run14 f344_hole14

def f344_p8 : PartialMachine := stepAt f344_p7 33 f344_c1
theorem f344_run33 : (knownRun f344_p7 33).isSome = true := by decide
theorem f344_hole33 : f344_p7 (readSlot (knownConfig f344_p7 33)) = none := by decide
theorem f344_path8 : RawRootPath f344_p8 :=
  stepAt_path f344_path7 33 f344_c1 f344_run33 f344_hole33

def f344_final : PartialMachine := stepAt f344_p8 87 f344_b1
theorem f344_run87 : (knownRun f344_p8 87).isSome = true := by decide
theorem f344_hole87 : f344_p8 (readSlot (knownConfig f344_p8 87)) = none := by decide
theorem f344_final_path : RawRootPath f344_final :=
  stepAt_path f344_path8 87 f344_b1 f344_run87 f344_hole87

theorem f344_final_only_hole :
    ∀ s : Slot, f344_final s = none ↔ s = ((3 : Fin 6), true) := by
  intro s
  rcases s with ⟨q, b⟩
  cases q using Fin.cases with
  | zero => cases b <;> decide
  | succ q =>
    cases q using Fin.cases with
    | zero => cases b <;> decide
    | succ q =>
      cases q using Fin.cases with
      | zero => cases b <;> decide
      | succ q =>
        cases q using Fin.cases with
        | zero => cases b <;> decide
        | succ q =>
          cases q using Fin.cases with
          | zero => cases b <;> decide
          | succ q =>
            cases q using Fin.cases with
            | zero => cases b <;> decide
            | succ q => exact Fin.elim0 q

/-! F368: 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD -/

def f368_a1 : Move := ⟨false, true, (2 : Fin 6)⟩
def f368_c0 : Move := ⟨false, false, (3 : Fin 6)⟩
def f368_d0 : Move := ⟨true, false, (4 : Fin 6)⟩
def f368_e0 : Move := ⟨false, false, (5 : Fin 6)⟩
def f368_f0 : Move := ⟨true, false, (0 : Fin 6)⟩
def f368_b1 : Move := ⟨false, true, (0 : Fin 6)⟩
def f368_f1 : Move := ⟨true, false, (3 : Fin 6)⟩
def f368_e1 : Move := ⟨true, false, (1 : Fin 6)⟩
def f368_c1 : Move := ⟨false, true, (0 : Fin 6)⟩

def f368_p1 : PartialMachine := raw0Child f368_a1
theorem f368_path1 : RawRootPath f368_p1 := raw0Child_path f368_a1

def f368_p2 : PartialMachine := stepAt f368_p1 3 f368_c0
theorem f368_run3 : (knownRun f368_p1 3).isSome = true := by decide
theorem f368_hole3 : f368_p1 (readSlot (knownConfig f368_p1 3)) = none := by decide
theorem f368_path2 : RawRootPath f368_p2 :=
  stepAt_path f368_path1 3 f368_c0 f368_run3 f368_hole3

def f368_p3 : PartialMachine := stepAt f368_p2 4 f368_d0
theorem f368_run4 : (knownRun f368_p2 4).isSome = true := by decide
theorem f368_hole4 : f368_p2 (readSlot (knownConfig f368_p2 4)) = none := by decide
theorem f368_path3 : RawRootPath f368_p3 :=
  stepAt_path f368_path2 4 f368_d0 f368_run4 f368_hole4

def f368_p4 : PartialMachine := stepAt f368_p3 5 f368_e0
theorem f368_run5 : (knownRun f368_p3 5).isSome = true := by decide
theorem f368_hole5 : f368_p3 (readSlot (knownConfig f368_p3 5)) = none := by decide
theorem f368_path4 : RawRootPath f368_p4 :=
  stepAt_path f368_path3 5 f368_e0 f368_run5 f368_hole5

def f368_p5 : PartialMachine := stepAt f368_p4 6 f368_f0
theorem f368_run6 : (knownRun f368_p4 6).isSome = true := by decide
theorem f368_hole6 : f368_p4 (readSlot (knownConfig f368_p4 6)) = none := by decide
theorem f368_path5 : RawRootPath f368_p5 :=
  stepAt_path f368_path4 6 f368_f0 f368_run6 f368_hole6

def f368_p6 : PartialMachine := stepAt f368_p5 8 f368_b1
theorem f368_run8 : (knownRun f368_p5 8).isSome = true := by decide
theorem f368_hole8 : f368_p5 (readSlot (knownConfig f368_p5 8)) = none := by decide
theorem f368_path6 : RawRootPath f368_p6 :=
  stepAt_path f368_path5 8 f368_b1 f368_run8 f368_hole8

def f368_p7 : PartialMachine := stepAt f368_p6 17 f368_f1
theorem f368_run17 : (knownRun f368_p6 17).isSome = true := by decide
theorem f368_hole17 : f368_p6 (readSlot (knownConfig f368_p6 17)) = none := by decide
theorem f368_path7 : RawRootPath f368_p7 :=
  stepAt_path f368_path6 17 f368_f1 f368_run17 f368_hole17

def f368_p8 : PartialMachine := stepAt f368_p7 19 f368_e1
theorem f368_run19 : (knownRun f368_p7 19).isSome = true := by decide
theorem f368_hole19 : f368_p7 (readSlot (knownConfig f368_p7 19)) = none := by decide
theorem f368_path8 : RawRootPath f368_p8 :=
  stepAt_path f368_path7 19 f368_e1 f368_run19 f368_hole19

def f368_final : PartialMachine := stepAt f368_p8 35 f368_c1
theorem f368_run35 : (knownRun f368_p8 35).isSome = true := by decide
theorem f368_hole35 : f368_p8 (readSlot (knownConfig f368_p8 35)) = none := by decide
theorem f368_final_path : RawRootPath f368_final :=
  stepAt_path f368_path8 35 f368_c1 f368_run35 f368_hole35

theorem f368_final_only_hole :
    ∀ s : Slot, f368_final s = none ↔ s = ((3 : Fin 6), true) := by
  intro s
  rcases s with ⟨q, b⟩
  cases q using Fin.cases with
  | zero => cases b <;> decide
  | succ q =>
    cases q using Fin.cases with
    | zero => cases b <;> decide
    | succ q =>
      cases q using Fin.cases with
      | zero => cases b <;> decide
      | succ q =>
        cases q using Fin.cases with
        | zero => cases b <;> decide
        | succ q =>
          cases q using Fin.cases with
          | zero => cases b <;> decide
          | succ q =>
            cases q using Fin.cases with
            | zero => cases b <;> decide
            | succ q => exact Fin.elim0 q

#print axioms f344_final_path
#print axioms f344_final_only_hole
#print axioms f368_final_path
#print axioms f368_final_only_hole

end BB6.Agent45Raw0FARPaths
