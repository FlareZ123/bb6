import Raw34GenericNestedDrain
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent40Raw34DrainInstantiations
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent40GenericNestedDrain

def ext (s : Bool) : Fin 6 := if s then 4 else 5

def helper (h : Bool) : Fin 6 := if h then 1 else 0

/-- Raw34 rows 56--59 and their E/F conjugates. -/
def pAB (s h e : Bool) : PartialMachine := fun slot =>
  match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => if h then none else some (some ⟨e,false,2⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => if h then some (some ⟨e,false,2⟩) else none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,helper h⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨true,true,ext s⟩)
  | 4,false => if s then some (some ⟨true,true,3⟩) else none
  | 5,false => if s then none else some (some ⟨true,true,3⟩)
  | _,_ => none

theorem atomsAB (s h e : Bool) : Atoms (pAB s h e) 2 3 [true,true] [false] e 2 1 2 1 := by
  constructor
  · intro L R; cases h <;> rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; cases s <;> rfl

theorem neverAB (s h e : Bool) (m : Machine) (hm : compatible (pAB s h e) m) : NeverHalts m :=
  neverOfAtoms (atomsAB s h e) 7 2 (by decide)
    (by intro L; cases s <;> rfl) [true,true]
    (by cases s <;> cases h <;> cases e <;> decide) m hm

/-- Row26: extension is a four-step detour through A and B. -/
def pLoop (s : Bool) : PartialMachine := fun slot =>
  match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,2⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,ext s⟩)
  | 4,false => if s then some (some ⟨true,false,0⟩) else none
  | 5,false => if s then none else some (some ⟨true,false,0⟩)
  | _,_ => none

theorem atomsLoop (s : Bool) : Atoms (pLoop s) 2 3 [true,true] [false] false 2 1 4 1 := by
  constructor
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; cases s <;> rfl

theorem neverLoop (s : Bool) (m : Machine) (hm : compatible (pLoop s) m) : NeverHalts m :=
  neverOfAtoms (atomsLoop s) 9 4 (by decide)
    (by intro L; cases s <;> rfl) [true,true]
    (by cases s <;> decide) m hm

/-- Row27: the marker frame is a one, not a zero, and blank extension
    follows a six-step detour through B/C/D. -/
def pZig (s : Bool) : PartialMachine := fun slot =>
  match slot.1.val,slot.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,3⟩)
  | 3,false => some (some ⟨true,false,2⟩)
  | 3,true => some (some ⟨false,true,ext s⟩)
  | 4,false => if s then some (some ⟨true,false,1⟩) else none
  | 4,true => if s then some (some ⟨true,true,3⟩) else none
  | 5,false => if s then none else some (some ⟨true,false,1⟩)
  | 5,true => if s then none else some (some ⟨true,true,3⟩)
  | _,_ => none

theorem atomsZig (s : Bool) : Atoms (pZig s) 2 3 [true,false] [true] true 2 1 2 1 := by
  constructor
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; rfl
  · intro L R; cases s <;> rfl

theorem neverZig (s : Bool) (m : Machine) (hm : compatible (pZig s) m) : NeverHalts m :=
  neverOfAtoms (atomsZig s) 11 6 (by decide)
    (by intro L; cases s <;> rfl) [true,true]
    (by cases s <;> decide) m hm

#print axioms neverAB
#print axioms neverLoop
#print axioms neverZig
end BB6.Agent40Raw34DrainInstantiations
