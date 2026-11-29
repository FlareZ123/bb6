import Agent23C1LBLeftDefect
import Agent23C1LBCode6Defects
import Agent23C1LBCode18Growth
import WeightedSymmetry

namespace BB6.Agent23C1LBExtra
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50Raw34Plan BB6.Agent16WeightedSymmetry

inductive Kind where
  | a | b | c | d | e | f | g | h | i | j | k | l | mirrorDefect | rightDefect | code18Growth

def target : Kind → PartialMachine
  | .a => BB6.Agent23C1LBNestedA.pA
  | .b => BB6.Agent23C1LBNested.p
  | .c => BB6.Agent23C1LBNested.pC
  | .d => BB6.Agent23C1LBBinary.p false
  | .e => BB6.Agent23C1LBBinary.p true
  | .f => BB6.Agent23C1LBBinary2.p .a
  | .g => BB6.Agent23C1LBBinary2.p .b
  | .h => BB6.Agent23C1LBBinary2.p .c
  | .i => BB6.Agent23C1LBBinary2.p .d
  | .j => BB6.Agent23C1LBDefect.p false
  | .k => BB6.Agent23C1LBDefect.p true
  | .l => BB6.Agent23C1LBLeftDefect.p
  | .mirrorDefect => BB6.Agent23C1LBMirrorDefect.p
  | .rightDefect => BB6.Agent23C1LBRightDefect.p
  | .code18Growth => BB6.Agent23C1LBCode18Growth.p

theorem never (k : Kind) (m : Machine) (h : compatible (target k) m) : NeverHalts m := by
  cases k with
  | a => exact BB6.Agent23C1LBNestedA.neverA m h
  | b => exact BB6.Agent23C1LBNested.never m h
  | c => exact BB6.Agent23C1LBNested.neverC m h
  | d => exact BB6.Agent23C1LBBinary.never false m h
  | e => exact BB6.Agent23C1LBBinary.never true m h
  | f => exact BB6.Agent23C1LBBinary2.never .a m h
  | g => exact BB6.Agent23C1LBBinary2.never .b m h
  | h => exact BB6.Agent23C1LBBinary2.never .c m h
  | i => exact BB6.Agent23C1LBBinary2.never .d m h
  | j => exact BB6.Agent23C1LBDefect.never false m h
  | k => exact BB6.Agent23C1LBDefect.never true m h
  | l => exact BB6.Agent23C1LBLeftDefect.never m h
  | mirrorDefect => exact BB6.Agent23C1LBMirrorDefect.never m h
  | rightDefect => exact BB6.Agent23C1LBRightDefect.never m h
  | code18Growth => exact BB6.Agent23C1LBCode18Growth.never m h

def ef : StatePerm := swapStates (4 : Fin 6) 5

inductive ExtraCert where
  | base (c : CompactCert)
  | nested (k : Kind) (swapped : Bool)

def extraCheck (B : Nat) (p : PartialMachine) : ExtraCert → Bool
  | .base c => compactCheck B p c
  | .nested k swapped => sameTable (if swapped then renamePartial ef p else p) (target k)

theorem extraSound (B : Nat) (p : PartialMachine) (c : ExtraCert)
    (h : extraCheck B p c = true) : Cover (WeightedBound B) p := by
  cases c with
  | base c => exact compactCheck_sound B p c h
  | nested k swapped =>
    cases swapped with
    | false =>
      have he : p = target k := sameTable_sound _ _ h
      rw [he]
      exact .leaf _ (fun m hm => weighted_of_never B m (never k m hm))
    | true =>
      have he : renamePartial ef p = target k := sameTable_sound _ _ h
      exact .leaf _ (weighted_cover_transport B ef (by decide) he (fun m hm => weighted_of_never B m (never k m hm)))

#print axioms extraSound

example : extraCheck 431 (table [21,7,22,8,11,15,16,23,3,0,14,6]) (.nested .a true) = true := by decide +kernel
example : extraCheck 431 (table [21,7,22,8,11,15,16,23,19,0,14,6]) (.nested .b true) = true := by decide +kernel
example : extraCheck 431 (table [21,7,22,8,11,15,16,23,14,6,18,0]) (.nested .c true) = true := by decide +kernel
example : extraCheck 431 (table [21,19,22,14,11,15,16,23,3,0,6,4]) (.nested .d true) = true := by decide +kernel
example : extraCheck 431 (table [21,19,22,14,11,15,16,23,3,0,18,4]) (.nested .e true) = true := by decide +kernel
end BB6.Agent23C1LBExtra
