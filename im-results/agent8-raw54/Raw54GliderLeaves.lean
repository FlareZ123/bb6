import Raw54RootCompose
import SweepPumping
import WeightedTNF

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false

namespace BB6.Agent28Raw54Gliders

open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay
open BB6.Agent8Raw54

/-- The blank seed at the first unresolved E1 transition.  The right list
    begins immediately to the right of the scanned cell. -/
def leftFamily (n : Nat) : Z0 :=
  ⟨4, [true], false :: (List.replicate n false ++ [true, true])⟩

/-- The same seed viewed as a right-moving marker with a growing left word. -/
def rightFamily (n : Nat) : Z0 :=
  ⟨4, true :: List.replicate n true, [false, true, true]⟩

theorem blankSeed (p : PartialMachine)
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB0 : p (1,false) = some (some ⟨true,true,2⟩))
    (hC0 : p (2,false) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩)) :
    run0 p 6 ⟨0,[],[]⟩ = some ⟨4,[true],[false,true,true]⟩ := by
  simp [run0, step0, move0, hA0, hB0, hC0, hD0, hD1]

/-- A three-step left glider.  Only the three displayed transition slots
    are inspected; R is an arbitrary untouched right tail. -/
theorem leftPump (p : PartialMachine) (x y : Fin 6)
    (hE : p (4,true) = some (some ⟨true,false,x⟩))
    (hX : p (x,false) = some (some ⟨true,true,y⟩))
    (hY : p (y,true) = some (some ⟨false,false,4⟩))
    (R : List Bool) :
    run0 p 3 ⟨4,[true],false :: R⟩ =
      some ⟨4,[true],false :: false :: R⟩ := by
  simp [run0, step0, move0, hE, hX, hY]

/-- A seven-step right glider.  Its right-hand frame is fixed while the
    all-one left word grows by one cell. -/
theorem rightPump (p : PartialMachine)
    (hE : p (4,true) = some (some ⟨true,true,0⟩))
    (hA : p (0,false) = some (some ⟨true,true,1⟩))
    (hB : p (1,true) = some (some ⟨true,true,2⟩))
    (hC : p (2,true) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (L : List Bool) :
    run0 p 7 ⟨4,true :: L,[false,true,true]⟩ =
      some ⟨4,true :: true :: L,[false,true,true]⟩ := by
  simp [run0, step0, move0, hE, hA, hB, hC, hD0, hD1]

theorem leftGrowth (p : PartialMachine) (x y : Fin 6)
    (hE : p (4,true) = some (some ⟨true,false,x⟩))
    (hX : p (x,false) = some (some ⟨true,true,y⟩))
    (hY : p (y,true) = some (some ⟨false,false,4⟩)) :
    ∀ n, run0 p 3 (leftFamily n) = some (leftFamily (n+1)) := by
  intro n
  have h := leftPump p x y hE hX hY
    (List.replicate n false ++ [true,true])
  simpa [leftFamily, List.replicate_succ] using h

theorem rightGrowth (p : PartialMachine)
    (hE : p (4,true) = some (some ⟨true,true,0⟩))
    (hA : p (0,false) = some (some ⟨true,true,1⟩))
    (hB : p (1,true) = some (some ⟨true,true,2⟩))
    (hC : p (2,true) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩)) :
    ∀ n, run0 p 7 (rightFamily n) = some (rightFamily (n+1)) := by
  intro n
  have h := rightPump p hE hA hB hC hD0 hD1 (List.replicate n true)
  simpa [rightFamily, List.replicate_succ] using h

/-- Positive-cost growth of a left glider implies nonhalting for every
    compatible completion, by the original zipper/source bridge. -/
theorem leftNever (p : PartialMachine) (x y : Fin 6)
    (hE : p (4,true) = some (some ⟨true,false,x⟩))
    (hX : p (x,false) = some (some ⟨true,true,y⟩))
    (hY : p (y,true) = some (some ⟨false,false,4⟩))
    (hSeed : run0 p 6 ⟨0,[],[]⟩ = some (leftFamily 0))
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p leftFamily 6 (fun _ => 3) hSeed
    (by intro n; omega)
    (leftGrowth p x y hE hX hY) m hm

/-- Positive-cost growth of a right glider implies nonhalting for every
    compatible completion, by the original zipper/source bridge. -/
theorem rightNever (p : PartialMachine)
    (hE : p (4,true) = some (some ⟨true,true,0⟩))
    (hA : p (0,false) = some (some ⟨true,true,1⟩))
    (hB : p (1,true) = some (some ⟨true,true,2⟩))
    (hC : p (2,true) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (hSeed : run0 p 6 ⟨0,[],[]⟩ = some (rightFamily 0))
    (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p rightFamily 6 (fun _ => 7) hSeed
    (by intro n; omega)
    (rightGrowth p hE hA hB hC hD0 hD1) m hm

/-- E1=1LA and B1=0LE: five other slots remain completely free. -/
abbrev oneLA : PartialMachine :=
  refine (rootChild ⟨true,false,0⟩) (1,true) (some ⟨false,false,4⟩)

/-- E1=1LB and C1=0LE: five other slots remain completely free. -/
abbrev oneLB : PartialMachine :=
  refine (rootChild ⟨true,false,1⟩) (2,true) (some ⟨false,false,4⟩)

/-- E1=1LE, E0=1RA and A1=0LE: four other slots remain free. -/
abbrev oneLE : PartialMachine :=
  refine (refine (rootChild ⟨true,false,4⟩) (4,false) (some ⟨true,true,0⟩))
    (0,true) (some ⟨false,false,4⟩)

/-- E1=1RA, B1=1RC and C1=0RD: four other slots remain free. -/
abbrev oneRA : PartialMachine :=
  refine (refine (rootChild ⟨true,true,0⟩) (1,true) (some ⟨true,true,2⟩))
    (2,true) (some ⟨false,true,3⟩)

theorem oneLA_never (m : Machine) (hm : compatible oneLA m) : NeverHalts m := by
  apply leftNever oneLA (0 : Fin 6) (1 : Fin 6) (by decide) (by decide) (by decide)
  · simpa [leftFamily] using
      blankSeed oneLA (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hm

theorem oneLB_never (m : Machine) (hm : compatible oneLB m) : NeverHalts m := by
  apply leftNever oneLB (1 : Fin 6) (2 : Fin 6) (by decide) (by decide) (by decide)
  · simpa [leftFamily] using
      blankSeed oneLB (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hm

theorem oneLE_never (m : Machine) (hm : compatible oneLE m) : NeverHalts m := by
  apply leftNever oneLE (4 : Fin 6) (0 : Fin 6) (by decide) (by decide) (by decide)
  · simpa [leftFamily] using
      blankSeed oneLE (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hm

theorem oneRA_never (m : Machine) (hm : compatible oneRA m) : NeverHalts m := by
  apply rightNever oneRA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [rightFamily] using
      blankSeed oneRA (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hm

/-- Turn any of these all-completion nonhalting proofs into a weighted Cover
    at an arbitrary bound. -/
theorem coverOfNever (B : Nat) (p : PartialMachine)
    (h : ∀ m, compatible p m → NeverHalts m) : Cover (WeightedBound B) p :=
  .leaf p (fun m hm => weighted_never B m (h m hm))

theorem oneLA_cover (B : Nat) : Cover (WeightedBound B) oneLA :=
  coverOfNever B oneLA oneLA_never

theorem oneLB_cover (B : Nat) : Cover (WeightedBound B) oneLB :=
  coverOfNever B oneLB oneLB_never

theorem oneLE_cover (B : Nat) : Cover (WeightedBound B) oneLE :=
  coverOfNever B oneLE oneLE_never

theorem oneRA_cover (B : Nat) : Cover (WeightedBound B) oneRA :=
  coverOfNever B oneRA oneRA_never

/-- E1=1RF: an eight-step rightward pump grows the left word by
    the two-cell block 01. -/
def rightFFamily (n : Nat) : Z0 :=
  ⟨4, true :: rep [false,true] n, [false,true,true]⟩

theorem rightFPump (p : PartialMachine)
    (hE : p (4,true) = some (some ⟨true,true,5⟩))
    (hF : p (5,false) = some (some ⟨false,true,0⟩))
    (hA : p (0,true) = some (some ⟨true,true,1⟩))
    (hB : p (1,true) = some (some ⟨true,true,2⟩))
    (hC : p (2,false) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (L : List Bool) :
    run0 p 8 ⟨4,true :: L,[false,true,true]⟩ =
      some ⟨4,true :: false :: true :: L,[false,true,true]⟩ := by
  simp [run0, step0, move0, hE, hF, hA, hB, hC, hD0, hD1]

theorem rightFGrowth (p : PartialMachine)
    (hE : p (4,true) = some (some ⟨true,true,5⟩))
    (hF : p (5,false) = some (some ⟨false,true,0⟩))
    (hA : p (0,true) = some (some ⟨true,true,1⟩))
    (hB : p (1,true) = some (some ⟨true,true,2⟩))
    (hC : p (2,false) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩)) :
    ∀ n, run0 p 8 (rightFFamily n) = some (rightFFamily (n+1)) := by
  intro n
  have h := rightFPump p hE hF hA hB hC hD0 hD1 (rep [false,true] n)
  simpa [rightFFamily, rep, List.append_assoc] using h

/-- E1=1RD: a nine-step pump grows a right-hand unary block. -/
def rightDFamily (n : Nat) : Z0 :=
  ⟨4,[true],[false,true] ++ List.replicate (n+1) true⟩

theorem rightDPump (p : PartialMachine)
    (hE1 : p (4,true) = some (some ⟨true,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (hE0 : p (4,false) = some (some ⟨true,true,0⟩))
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB1 : p (1,true) = some (some ⟨false,false,4⟩))
    (R : List Bool) :
    run0 p 9 ⟨4,[true],[false,true,true] ++ R⟩ =
      some ⟨4,[true],[false,true,true,true] ++ R⟩ := by
  simp [run0, step0, move0, hE1, hD0, hD1, hE0, hA0, hB1]

theorem rightDGrowth (p : PartialMachine)
    (hE1 : p (4,true) = some (some ⟨true,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (hE0 : p (4,false) = some (some ⟨true,true,0⟩))
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB1 : p (1,true) = some (some ⟨false,false,4⟩)) :
    ∀ n, run0 p 9 (rightDFamily n) = some (rightDFamily (n+1)) := by
  intro n
  have h := rightDPump p hE1 hD0 hD1 hE0 hA0 hB1 (List.replicate n true)
  simpa [rightDFamily, List.replicate_succ, List.append_assoc] using h

/-- E1=1RF, F0=0RA, A1=1RB and B1=1RC: three other slots remain free. -/
abbrev oneRF : PartialMachine :=
  refine (refine (refine (rootChild ⟨true,true,5⟩) (5,false) (some ⟨false,true,0⟩))
    (0,true) (some ⟨true,true,1⟩)) (1,true) (some ⟨true,true,2⟩)

/-- E1=1RD, E0=1RA and B1=0LE: four other slots remain free. -/
abbrev oneRD : PartialMachine :=
  refine (refine (rootChild ⟨true,true,3⟩) (4,false) (some ⟨true,true,0⟩))
    (1,true) (some ⟨false,false,4⟩)

theorem oneRF_never (m : Machine) (hm : compatible oneRF m) : NeverHalts m := by
  apply never_of_growth oneRF rightFFamily 6 (fun _ => 8)
  · simpa [rightFFamily, rep] using
      blankSeed oneRF (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro n
    omega
  · exact rightFGrowth oneRF (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact hm

theorem oneRD_never (m : Machine) (hm : compatible oneRD m) : NeverHalts m := by
  apply never_of_growth oneRD rightDFamily 6 (fun _ => 9)
  · simpa [rightDFamily] using
      blankSeed oneRD (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro n
    omega
  · exact rightDGrowth oneRD (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact hm

theorem oneRF_cover (B : Nat) : Cover (WeightedBound B) oneRF :=
  coverOfNever B oneRF oneRF_never

theorem oneRD_cover (B : Nat) : Cover (WeightedBound B) oneRD :=
  coverOfNever B oneRD oneRD_never

/-- E1=0LF reaches a stable six-step cycle after a six-step transient.
    The four unmentioned slots remain arbitrary. -/
def zeroLFFamily (_n : Nat) : Z0 :=
  ⟨4,[true,false],[false,true,true]⟩

theorem zeroLFEntry (p : PartialMachine)
    (hE1 : p (4,true) = some (some ⟨false,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,0⟩))
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB0 : p (1,false) = some (some ⟨true,true,2⟩))
    (hC1 : p (2,true) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩)) :
    run0 p 6 ⟨4,[true],[false,true,true]⟩ =
      some ⟨4,[true,false],[false,true,true]⟩ := by
  simp [run0, step0, move0, hE1, hF0, hA0, hB0, hC1, hD1]

theorem zeroLFPump (p : PartialMachine)
    (hE1 : p (4,true) = some (some ⟨false,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,0⟩))
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB0 : p (1,false) = some (some ⟨true,true,2⟩))
    (hC1 : p (2,true) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩)) :
    run0 p 6 (zeroLFFamily 0) = some (zeroLFFamily 0) := by
  simp [run0, step0, move0, zeroLFFamily, hE1, hF0, hA0, hB0, hC1, hD1]

theorem zeroLFSeed (p : PartialMachine)
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB0 : p (1,false) = some (some ⟨true,true,2⟩))
    (hC0 : p (2,false) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (hE1 : p (4,true) = some (some ⟨false,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,0⟩))
    (hC1 : p (2,true) = some (some ⟨true,false,3⟩)) :
    run0 p 12 ⟨0,[],[]⟩ = some (zeroLFFamily 0) := by
  rw [show 12 = 6 + 6 by omega, run0_add]
  rw [blankSeed p hA0 hB0 hC0 hD0 hD1]
  simpa [zeroLFFamily] using zeroLFEntry p hE1 hF0 hA0 hB0 hC1 hD1

/-- E1=0LF, F0=0RA and C1=1LD: four other slots remain free. -/
abbrev zeroLF : PartialMachine :=
  refine (refine (rootChild ⟨false,false,5⟩) (5,false) (some ⟨false,true,0⟩))
    (2,true) (some ⟨true,false,3⟩)

theorem zeroLF_never (m : Machine) (hm : compatible zeroLF m) : NeverHalts m := by
  apply never_of_growth zeroLF zeroLFFamily 12 (fun _ => 6)
  · simpa [zeroLFFamily] using
      zeroLFSeed zeroLF (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  · intro n
    omega
  · intro n
    simpa [zeroLFFamily] using
      zeroLFPump zeroLF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hm

theorem zeroLF_cover (B : Nat) : Cover (WeightedBound B) zeroLF :=
  coverOfNever B zeroLF zeroLF_never

/-- E1=1LF and F0=0RE: after an eight-step blank prefix, a two-step
    exact cycle remains.  Five other slots are free. -/
def oneLFFamily (_n : Nat) : Z0 :=
  ⟨4,[true,false],[false,true,true]⟩

theorem oneLFEntry (p : PartialMachine)
    (hE1 : p (4,true) = some (some ⟨true,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,4⟩)) :
    run0 p 2 ⟨4,[true],[false,true,true]⟩ =
      some ⟨4,[true,false],[false,true,true]⟩ := by
  simp [run0, step0, move0, hE1, hF0]

theorem oneLFPump (p : PartialMachine)
    (hE1 : p (4,true) = some (some ⟨true,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,4⟩)) :
    run0 p 2 (oneLFFamily 0) = some (oneLFFamily 0) := by
  simp [run0, step0, move0, oneLFFamily, hE1, hF0]

theorem oneLFSeed (p : PartialMachine)
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB0 : p (1,false) = some (some ⟨true,true,2⟩))
    (hC0 : p (2,false) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (hE1 : p (4,true) = some (some ⟨true,false,5⟩))
    (hF0 : p (5,false) = some (some ⟨false,true,4⟩)) :
    run0 p 8 ⟨0,[],[]⟩ = some (oneLFFamily 0) := by
  rw [show 8 = 6 + 2 by omega, run0_add]
  rw [blankSeed p hA0 hB0 hC0 hD0 hD1]
  simpa [oneLFFamily] using oneLFEntry p hE1 hF0

/-- E1=1LF, F0=0RE: five other slots remain free. -/
abbrev oneLF : PartialMachine :=
  refine (rootChild ⟨true,false,5⟩) (5,false) (some ⟨false,true,4⟩)

theorem oneLF_never (m : Machine) (hm : compatible oneLF m) : NeverHalts m := by
  apply never_of_growth oneLF oneLFFamily 8 (fun _ => 2)
  · simpa [oneLFFamily] using
      oneLFSeed oneLF (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  · intro n
    omega
  · intro n
    simpa [oneLFFamily] using oneLFPump oneLF (by decide) (by decide)
  · exact hm

/-- E1=1LC, E0=0RA and C1=1RE: four other slots remain free. -/
abbrev oneLC : PartialMachine :=
  refine (refine (rootChild ⟨true,false,2⟩) (4,false) (some ⟨false,true,0⟩))
    (2,true) (some ⟨true,true,4⟩)

def oneLCFamily (_n : Nat) : Z0 :=
  ⟨2,[true,true,true,false],[true]⟩

theorem oneLCEntry (p : PartialMachine)
    (hE1 : p (4,true) = some (some ⟨true,false,2⟩))
    (hC0 : p (2,false) = some (some ⟨false,true,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (hE0 : p (4,false) = some (some ⟨false,true,0⟩))
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB0 : p (1,false) = some (some ⟨true,true,2⟩)) :
    run0 p 6 ⟨4,[true],[false,true,true]⟩ =
      some (oneLCFamily 0) := by
  simp [run0, step0, move0, oneLCFamily, hE1, hC0, hD1, hE0, hA0, hB0]

theorem oneLCPump (p : PartialMachine)
    (hE1 : p (4,true) = some (some ⟨true,false,2⟩))
    (hC1 : p (2,true) = some (some ⟨true,true,4⟩)) :
    run0 p 2 (oneLCFamily 0) = some (oneLCFamily 0) := by
  simp [run0, step0, move0, oneLCFamily, hE1, hC1]

theorem oneLCSeed (p : PartialMachine)
    (hA0 : p (0,false) = some (some ⟨true,true,1⟩))
    (hB0 : p (1,false) = some (some ⟨true,true,2⟩))
    (hC0 : p (2,false) = some (some ⟨false,true,3⟩))
    (hD0 : p (3,false) = some (some ⟨true,false,3⟩))
    (hD1 : p (3,true) = some (some ⟨false,false,4⟩))
    (hE1 : p (4,true) = some (some ⟨true,false,2⟩))
    (hE0 : p (4,false) = some (some ⟨false,true,0⟩)) :
    run0 p 12 ⟨0,[],[]⟩ = some (oneLCFamily 0) := by
  rw [show 12 = 6 + 6 by omega, run0_add]
  rw [blankSeed p hA0 hB0 hC0 hD0 hD1]
  simpa [oneLCFamily] using oneLCEntry p hE1 hC0 hD1 hE0 hA0 hB0

theorem oneLC_never (m : Machine) (hm : compatible oneLC m) : NeverHalts m := by
  apply never_of_growth oneLC oneLCFamily 12 (fun _ => 2)
  · simpa [oneLCFamily] using
      oneLCSeed oneLC (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  · intro n
    omega
  · intro n
    simpa [oneLCFamily] using oneLCPump oneLC (by decide) (by decide)
  · exact hm

theorem oneLF_cover (B : Nat) : Cover (WeightedBound B) oneLF :=
  coverOfNever B oneLF oneLF_never

theorem oneLC_cover (B : Nat) : Cover (WeightedBound B) oneLC :=
  coverOfNever B oneLC oneLC_never

#print axioms leftPump
#print axioms rightPump
#print axioms oneLA_never
#print axioms oneLB_never
#print axioms oneLE_never
#print axioms oneRA_never
#print axioms oneLA_cover
#print axioms oneLB_cover
#print axioms oneLE_cover
#print axioms oneRA_cover
#print axioms oneRF_never
#print axioms oneRD_never
#print axioms zeroLF_never
#print axioms zeroLF_cover
#print axioms oneLF_never
#print axioms oneLF_cover
#print axioms oneLC_never
#print axioms oneLC_cover

end BB6.Agent28Raw54Gliders
