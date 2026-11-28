import Raw56LE0RAUniformCounter

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56LE0RA.AllCounters
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4Raw56LE0RA.Counter
namespace R00
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false],[false,true,true,true,true,false,false,false],[false,false,false,true,true,true,true,false],[true,true,true,true,true,true,true,false]]
def T : List (List Bool) := [[],[true,true,true],[false,true,true,true,true],[false,false,false,true,true,true,true],[true,true,true,true,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true,true,true,true,false]
  b := true
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 12
  eraseCost := 8
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨9,[false,true,true,true,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨17,[false,false,false,true,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨5,[true,true,true,true,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨9,[false,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨17,[false,false,false,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨5,[true,true,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨25,[false,false,false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨19,[false,true,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R00

namespace R01
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false],[true,true,true,false,false,false],[false,false,true,false,false,false],[false,false,true,true,true,false]]
def T : List (List Bool) := [[],[true,true,true],[false,false,true],[false,false,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [false,true,true,true,false]
  b := false
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 10
  eraseCost := 6
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨3,[false,false,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨13,[false,false,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨3,[false,false,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨13,[false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨21,[false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨13,[false,false,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R01

namespace R02
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false],[true,true,true,false,false],[false,false,true,false,false],[false,false,true,true,true]]
def T : List (List Bool) := [[],[true,true,true],[false,false,true],[false,false,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [false,true,true,true]
  b := false
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 9
  eraseCost := 5
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨3,[false,false,true,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨13,[false,false,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨3,[false,false,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨13,[false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨19,[false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨13,[false,false,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R02

namespace R03
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,1⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false,false],[false,true,true,true,false,false,false],[true,true,true,true,true,true,true]]
def T : List (List Bool) := [[],[false,true,true,true],[true,true,true,true,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true,true,true,true]
  b := true
  q := 0
  frame := []
  rightFrame := []
  enterCost := 1
  carryCost := 7
  eraseCost := 7
  finishCost := 0
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · refine ⟨7,[false,true,true,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨13,[true,true,true,true,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · refine ⟨7,[false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨13,[true,true,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨21,[false,false,false,false,false,false,false]++[false,true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[]++r⟩ := by
  exact ⟨21,[true,true,true,true,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R03

namespace R04
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false]
def ones : List Bool := [true,true,true,true]
def D : List (List Bool) := [[false,false,false,false],[true,true,true,false],[false,true,true,true]]
def T : List (List Bool) := [[],[true,true,true],[false,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true]
  b := false
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 6
  eraseCost := 4
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨11,[false,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨11,[false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨15,[false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨21,[false,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R04

namespace R05
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false]
def ones : List Bool := [true,true,true,true]
def D : List (List Bool) := [[false,false,false,false],[true,true,true,false],[false,true,true,true]]
def T : List (List Bool) := [[],[true,true,true],[false,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true]
  b := false
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 6
  eraseCost := 4
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨9,[false,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨9,[false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨15,[false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨19,[false,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R05

namespace R06
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,2⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false,false],[false,true,true,true,false,false,false],[true,true,true,true,true,true,true]]
def T : List (List Bool) := [[],[false,true,true,true],[true,true,true,true,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true,true,true,true]
  b := true
  q := 0
  frame := []
  rightFrame := []
  enterCost := 1
  carryCost := 7
  eraseCost := 7
  finishCost := 0
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · refine ⟨7,[false,true,true,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨13,[true,true,true,true,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · refine ⟨7,[false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨13,[true,true,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨21,[false,false,false,false,false,false,false]++[false,true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[]++r⟩ := by
  exact ⟨21,[true,true,true,true,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R06

namespace R07
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,false,2⟩)
  | 5,true => some (some ⟨true,false,5⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false]
def ones : List Bool := [true,true,true,true]
def D : List (List Bool) := [[false,false,false,false],[true,true,true,false],[false,true,true,true]]
def T : List (List Bool) := [[],[true,true,true],[false,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true]
  b := false
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 8
  eraseCost := 4
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨13,[false,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨13,[false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨17,[false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨23,[false,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R07

namespace R08
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false,false],[true,true,true,false,false,false,false],[false,false,false,true,true,true,false],[true,true,true,true,true,true,false]]
def T : List (List Bool) := [[],[true,true,true],[false,false,false,true,true,true],[true,true,true,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true,true,true,false]
  b := true
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 9
  eraseCost := 7
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨13,[false,false,false,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨5,[true,true,true,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨13,[false,false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨5,[true,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨21,[false,false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨23,[false,false,false,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R08

namespace R09
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false],[true,true,true,false,false,false],[false,true,false,false,false,false],[false,false,true,true,true,false],[true,true,false,true,true,false]]
def T : List (List Bool) := [[],[true,true,true],[false,true,false],[false,false,true,true,true],[true,true,false,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,false,true,true,false]
  b := true
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 6
  eraseCost := 6
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨5,[false,true,false,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨9,[false,false,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨7,[true,true,false,true,true,false],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨5,[false,true,false],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨9,[false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨7,[true,true,false,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨17,[false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨15,[false,true,false],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R09

namespace R10
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,false,5⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false],[true,true,true,false,false,false],[false,true,false,false,false,false],[false,false,true,true,true,false],[true,true,false,true,true,false]]
def T : List (List Bool) := [[],[true,true,true],[false,true,false],[false,false,true,true,true],[true,true,false,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,false,true,true,false]
  b := true
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 6
  eraseCost := 6
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨5,[false,true,false,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨11,[false,false,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨7,[true,true,false,true,true,false],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨5,[false,true,false],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨11,[false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨7,[true,true,false,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨17,[false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨15,[false,true,false],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R10

namespace R11
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,2⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false,false],[true,true,true,false,false,false,false],[false,false,false,true,true,true,false],[true,true,true,true,true,true,false]]
def T : List (List Bool) := [[],[true,true,true],[false,false,false,true,true,true],[true,true,true,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true,true,true,false]
  b := true
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 7
  eraseCost := 7
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨11,[false,false,false,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨5,[true,true,true,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨11,[false,false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨5,[true,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨19,[false,false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨21,[false,false,false,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R11

namespace R12
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,2⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false,false,false],[true,true,true,false,false,false,false,false],[false,true,true,true,true,true,false,false],[true,true,true,true,true,true,true,true]]
def T : List (List Bool) := [[],[true,true,true],[false,true,true,true,true,true],[true,true,true,true,true,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true,true,true,true,true]
  b := true
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 8
  eraseCost := 8
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨13,[false,true,true,true,true,true,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨15,[true,true,true,true,true,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨13,[false,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨15,[true,true,true,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨21,[false,false,false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨23,[false,true,true,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R12

namespace R13
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false],[true,true,true,false,false,false],[false,false,true,true,true,false],[false,false,false,true,true,true],[true,true,true,true,true,true]]
def T : List (List Bool) := [[],[true,true,true],[false,false,true,true,true],[false,false,false,true,true,true],[true,true,true,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true,true,true]
  b := true
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 6
  eraseCost := 6
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨9,[false,false,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨23,[false,false,false,true,true,true],by decide,?_⟩
      intro L R; rfl
    · refine ⟨5,[true,true,true,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨9,[false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨23,[false,false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨5,[true,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨17,[false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨19,[false,false,true,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R13

namespace R14
def table : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨true,true,1⟩)
  | _,_ => none
def zero : List Bool := [false,false,false,false,false,false]
def ones : List Bool := [true,true,true,true,true,true]
def D : List (List Bool) := [[false,false,false,false,false,false],[true,true,true,false,false,false],[false,false,true,true,false,false],[false,false,true,true,true,false],[false,false,false,true,true,true],[true,true,true,true,true,true]]
def T : List (List Bool) := [[],[true,true,true],[false,false,true,true],[false,false,true,true,true],[false,false,false,true,true,true],[true,true,true,true,true,true]]
def cert : UniformCounter.Certificate table where
  D := D
  T := T
  zero := zero
  O := ones
  I := [true,true,true,true,true]
  b := true
  q := 1
  frame := [true]
  rightFrame := [false]
  enterCost := 2
  carryCost := 6
  eraseCost := 6
  finishCost := 1
  positive := by decide
  zero_mem := by decide
  enter := by intro r; rfl
  carry := by intro L R; rfl
  erase := by intro L R; rfl
  finish := by intro R; rfl
  middle := by
    intro a ha hn
    simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true,false,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨7,[false,false,true,true,false,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨17,[false,false,true,true,true,false],by decide,?_⟩
      intro L R; rfl
    · refine ⟨23,[false,false,false,true,true,true],by decide,?_⟩
      intro L R; rfl
    · refine ⟨5,[true,true,true,true,true,true],by decide,?_⟩
      intro L R; rfl
    · exact False.elim (hn rfl)
  terminal := by
    intro s hs
    simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨5,[true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨7,[false,false,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨17,[false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨23,[false,false,false,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨5,[true,true,true,true,true,true],Code.terminal (by decide),?_⟩
      intro L; rfl
    · refine ⟨17,[false,false,false,false,false,false]++[true,true,true],Code.cons (by decide) (Code.terminal (by decide)),?_⟩
      intro L; rfl
theorem entry : ∃ k r, Code D T r ∧ run0 table k ⟨0,[],[]⟩ = some ⟨4,[false],[false]++r⟩ := by
  exact ⟨17,[false,false,true,true],Code.terminal (by decide),rfl⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := UniformCounter.never cert entry m hm
#print axioms never
end R14
end BB6.Agent4Raw56LE0RA.AllCounters
