/-
A self-contained audit of the primitive transitions exercised by the q0151
source macros. The transition table and finite inputs below are transcribed
from Q0151SourceMacro.lean and Q0151Retreat.lean.

This does not prove the nonhalting theorem. It proves the narrower scope fact
that every defined transition of the q0151 partial machine is used by at
least one of the existing finite macro traces. Thus the current macro library
cannot be reused unchanged after deleting a second defined transition.
-/
inductive Q0151State where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

open Q0151State

structure Q0151Move where
  write : Bool
  right : Bool
  next : Q0151State
  deriving DecidableEq, Repr

def q0151Transition : Q0151State → Bool → Option Q0151Move
  | .A, false => some ⟨true,  true,  .B⟩
  | .A, true  => some ⟨true,  false, .C⟩
  | .B, false => some ⟨true,  true,  .C⟩
  | .B, true  => some ⟨false, true,  .D⟩
  | .C, false => some ⟨false, false, .A⟩
  | .C, true  => some ⟨true,  true,  .D⟩
  | .D, false => some ⟨true,  true,  .B⟩
  | .D, true  => some ⟨false, true,  .E⟩
  | .E, false => some ⟨true,  false, .C⟩
  | .E, true  => some ⟨true,  true,  .F⟩
  | .F, false => none
  | .F, true  => some ⟨false, true,  .C⟩

structure Q0151Z where
  q : Q0151State
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

/-- Same packed one-step convention as SweepPumping.move0. -/
def q0151Step (z : Q0151Z) : Option Q0151Z :=
  match z.l with
  | [] => none
  | a :: l =>
    match q0151Transition z.q a with
    | none => none
    | some mv =>
      if mv.right then
        match z.r with
        | [] => none
        | b :: r => some ⟨mv.next, b :: mv.write :: l, r⟩
      else
        some ⟨mv.next, l, mv.write :: z.r⟩

/-- Record the (state, scanned-symbol) pair at each primitive step. -/
def q0151Trace : Nat → Q0151Z → Option (List (Q0151State × Bool))
  | 0, _ => some []
  | n + 1, z =>
    let b := z.l.headD false
    match q0151Step z with
    | none => none
    | some z' => (q0151Trace n z').map (fun rest => (z.q, b) :: rest)

structure Q0151Path where
  q : Q0151State
  l : List Bool
  r : List Bool
  steps : Nat
  deriving DecidableEq, Repr

def Q0151Path.run (path : Q0151Path) :=
  q0151Trace path.steps ⟨path.q, path.l, path.r⟩

/-- The rightGadget finite inputs from Q0151SourceMacro.lean. -/
def rightPath (q : Q0151State) (I : List Bool) (x : Bool) (steps : Nat) : Q0151Path :=
  ⟨q, [I.headD false], I.drop 1 ++ [x], steps⟩

/-- The eight families of finite Auto.knownRun p inputs from Q0151Retreat.lean,
    with both values of each universally quantified Boolean parameter. -/
def paths : List Q0151Path :=
  [ rightPath .B [true, false] false 2, rightPath .B [true, false] true 2
  , rightPath .C [true, false] false 2, rightPath .C [true, false] true 2
  , rightPath .B [true, true] false 2, rightPath .B [true, true] true 2
  , rightPath .C [true, true] false 2, rightPath .C [true, true] true 2
  , rightPath .E [true, true, true, true] false 4
  , rightPath .E [true, true, true, true] true 4
  , rightPath .E [true, true, false] false 5, rightPath .E [true, true, false] true 5
  , rightPath .E [true, true, true, false] false 4
  , rightPath .E [true, true, true, false] true 4
  , ⟨.C, [true, false], [true, false], 5⟩
  , ⟨.C, [true, true], [true, false], 5⟩
  , ⟨.C, [false, true, false], [true, false], 2⟩
  , ⟨.C, [false, true, true], [true, false], 2⟩
  , ⟨.C, [false, false], [true, false, false], 5⟩
  , ⟨.C, [false, false], [true, false, true], 5⟩
  , ⟨.B, [false, false], [false], 3⟩
  , ⟨.B, [false, true], [false], 3⟩
  , ⟨.C, [false, true, false], [], 2⟩
  , ⟨.C, [false, true, true], [], 2⟩
  , ⟨.E, [false, false, true, false], [], 3⟩
  , ⟨.E, [false, false, true, true], [], 3⟩
  , ⟨.E, [false, false, false], [true, false], 6⟩
  , ⟨.E, [false, false, false], [true, true], 6⟩
  , ⟨.E, [false, false, false], [false, false], 6⟩
  ]

def pathsComplete : Bool :=
  paths.all fun path =>
    match path.run with
    | none => false
    | some trace => trace.length == path.steps

def usedTransitions : List (Q0151State × Bool) :=
  paths.flatMap fun path => path.run.getD []

def allTransitionPairs : List (Q0151State × Bool) :=
  [ (.A, false), (.A, true), (.B, false), (.B, true)
  , (.C, false), (.C, true), (.D, false), (.D, true)
  , (.E, false), (.E, true), (.F, false), (.F, true)
  ]

def definedTransitions : List (Q0151State × Bool) :=
  allTransitionPairs.filter fun t => q0151Transition t.1 t.2 ≠ none

theorem definedTransitionListExact :
    definedTransitions =
      [ (.A, false), (.A, true), (.B, false), (.B, true)
      , (.C, false), (.C, true), (.D, false), (.D, true)
      , (.E, false), (.E, true), (.F, true) ] := by
  decide

theorem allSourceMacroTracesComplete : pathsComplete = true := by
  decide

theorem everyDefinedTransitionUsed :
    ∀ t ∈ definedTransitions, t ∈ usedTransitions := by
  decide

#print axioms definedTransitionListExact
#print axioms allSourceMacroTracesComplete
#print axioms everyDefinedTransitionUsed

/-- Number of distinct base-trace branches that exercise a transition. -/
def pathUses (t : Q0151State × Bool) (path : Q0151Path) : Bool :=
  (path.run.getD []).contains t

def transitionPathUseCount (t : Q0151State × Bool) : Nat :=
  (paths.filter fun path => pathUses t path).length

theorem transitionPathUseCounts :
    transitionPathUseCount (.A, false) = 7 ∧
    transitionPathUseCount (.A, true) = 10 ∧
    transitionPathUseCount (.B, false) = 9 ∧
    transitionPathUseCount (.B, true) = 4 ∧
    transitionPathUseCount (.C, false) = 17 ∧
    transitionPathUseCount (.C, true) = 15 ∧
    transitionPathUseCount (.D, false) = 9 ∧
    transitionPathUseCount (.D, true) = 10 ∧
    transitionPathUseCount (.E, false) = 7 ∧
    transitionPathUseCount (.E, true) = 6 ∧
    transitionPathUseCount (.F, true) = 6 := by
  decide

#print axioms transitionPathUseCounts



/-- The 15 named macro families occupy consecutive blocks in paths:
    b10,c10,b11,c11,e4,e2,e3,scan1,scan2,pop,bBlank,cBlank,eTurn,repairOne,repairEmpty. -/
def familyPaths : Nat → List Q0151Path
  | 0 => (paths.drop 0).take 2
  | 1 => (paths.drop 2).take 2
  | 2 => (paths.drop 4).take 2
  | 3 => (paths.drop 6).take 2
  | 4 => (paths.drop 8).take 2
  | 5 => (paths.drop 10).take 2
  | 6 => (paths.drop 12).take 2
  | 7 => (paths.drop 14).take 2
  | 8 => (paths.drop 16).take 2
  | 9 => (paths.drop 18).take 2
  | 10 => (paths.drop 20).take 2
  | 11 => (paths.drop 22).take 2
  | 12 => (paths.drop 24).take 2
  | 13 => (paths.drop 26).take 2
  | _ => (paths.drop 28).take 1

def familyUses (family : Nat) (t : Q0151State × Bool) : Bool :=
  (familyPaths family).any fun path => pathUses t path

def familyCovers (families : List Nat) : Bool :=
  definedTransitions.all fun t => families.any fun family => familyUses family t

def allMacroFamilies : List Nat := List.range 15

def familyPairs : List (List Nat) :=
  allMacroFamilies.flatMap fun a =>
    (allMacroFamilies.filter fun b => a < b).map fun b => [a, b]

def familyTriples : List (List Nat) :=
  allMacroFamilies.flatMap fun a =>
    (allMacroFamilies.filter fun b => a < b).flatMap fun b =>
      (allMacroFamilies.filter fun c => b < c).map fun c => [a, b, c]

def noPairCoversAll : Bool :=
  familyPairs.all fun fs => !(familyCovers fs)

def coveringTriples : List (List Nat) :=
  familyTriples.filter familyCovers

theorem noTwoMacroFamiliesCoverAllTransitions : noPairCoversAll = true := by
  decide

theorem uniqueThreeFamilyTransitionCover :
    coveringTriples = [[0, 5, 7]] := by
  decide

theorem b10_e2_scan1_cover_all_transitions :
    familyCovers [0, 5, 7] = true := by
  decide

#print axioms noTwoMacroFamiliesCoverAllTransitions
#print axioms uniqueThreeFamilyTransitionCover
#print axioms b10_e2_scan1_cover_all_transitions


/-- Transitions that no existing macro family avoiding t can exercise,
    excluding t itself from the target set. -/
def familiesAvoiding (t : Q0151State × Bool) : List Nat :=
  allMacroFamilies.filter fun family => !(familyUses family t)

def uncoveredWhenAvoiding (t : Q0151State × Bool) : List (Q0151State × Bool) :=
  definedTransitions.filter fun u =>
    u != t && !(familiesAvoiding t).any fun family => familyUses family u

theorem transitionAvoidanceObstructions :
    uncoveredWhenAvoiding (.A, false) = [] ∧
    uncoveredWhenAvoiding (.A, true) = [] ∧
    uncoveredWhenAvoiding (.B, false) = [(.A, false)] ∧
    uncoveredWhenAvoiding (.B, true) = [] ∧
    uncoveredWhenAvoiding (.C, false) =
      [(.A, false), (.A, true), (.B, false), (.E, false)] ∧
    uncoveredWhenAvoiding (.C, true) = [] ∧
    uncoveredWhenAvoiding (.D, false) = [] ∧
    uncoveredWhenAvoiding (.D, true) = [] ∧
    uncoveredWhenAvoiding (.E, false) = [] ∧
    uncoveredWhenAvoiding (.E, true) = [(.F, true)] ∧
    uncoveredWhenAvoiding (.F, true) = [(.E, true)] := by
  decide

#print axioms transitionAvoidanceObstructions


/-- The same finite blank-tape semantics, with one additional transition
    deleted from the q0151 table. -/
def q0151StepWithHole (hole : Q0151State × Bool) (z : Q0151Z) : Option Q0151Z :=
  match z.l with
  | [] => none
  | a :: l =>
    if (z.q, a) = hole then none else
      match q0151Transition z.q a with
      | none => none
      | some mv =>
        if mv.right then
          match z.r with
          | [] => none
          | b :: r => some ⟨mv.next, b :: mv.write :: l, r⟩
        else
          some ⟨mv.next, l, mv.write :: z.r⟩

def q0151TraceWithHole :
    Nat → (Q0151State × Bool) → Q0151Z → Option (List (Q0151State × Bool))
  | 0, _, _ => some []
  | n + 1, hole, z =>
    let b := z.l.headD false
    match q0151StepWithHole hole z with
    | none => none
    | some z' =>
      (q0151TraceWithHole n hole z').map (fun rest => (z.q, b) :: rest)

def allAdditionalHolesHaltWithin50 : Bool :=
  definedTransitions.all fun hole =>
    (q0151TraceWithHole 50 hole blankStart).isNone

theorem q0151OneHoleCylinderIsMaximalWithin50 :
    allAdditionalHolesHaltWithin50 = true := by
  decide

#print axioms q0151OneHoleCylinderIsMaximalWithin50


theorem blankRunAvoidsF0 :
    blankTrace.contains (.F, false) = false := by
  decide

#print axioms blankRunAvoidsF0
