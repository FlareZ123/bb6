import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCOneRAOverlap
open BB6Coverage BB6Coverage.Agent31Pump

/-- F0 is the only hole. A three-cell overlapping radix-four counter. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,0⟩)
  | 4,false => some (some ⟨true,true,3⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def O (n : Nat) : List Bool := rep [true] n
def C (R : List Bool) : Z0 := ⟨2,[false],R⟩
def A (k : Nat) (x : Bool) (R : List Bool) : Z0 :=
  ⟨0,x::(O (3*k+1) ++ [false]),R⟩

theorem ones_add (a b : Nat) : O (a+b) = O a ++ O b := by
  induction a with
  | zero => simp [O,rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true :: O (a+b) = true :: O a ++ O b
    rw [ih]
    rfl

theorem sweep (n : Nat) (R : List Bool) :
    run0 table n ⟨2,O n ++ [false],R⟩ = some (C (O n ++ R)) := by
  have h := sweepL table 2 [] [] [true] [true] 1
    (by intro L R; rfl) n [false] R
  simpa only [C,O,List.append_nil,List.nil_append,Nat.one_mul] using h

theorem clear11 (k : Nat) (R : List Bool) :
    run0 table (5+(3*k+1)) (A k true (true::true::R)) =
      some (C (O (3*k+1) ++ false::true::false::R)) := by
  have h : run0 table 5 (A k true (true::true::R)) =
      some ⟨2,O (3*k+1) ++ [false],false::true::false::R⟩ := by rfl
  exact join0 h (sweep (3*k+1) (false::true::false::R))

theorem clear10 (k : Nat) (R : List Bool) :
    run0 table (2+(3*k+2)) (A k false (true::false::R)) =
      some (C (O (3*k+1) ++ true::false::false::R)) := by
  have h : run0 table 2 (A k false (true::false::R)) =
      some ⟨2,O (3*k+2) ++ [false],false::false::R⟩ := by rfl
  have H := join0 h (sweep (3*k+2) (false::false::R))
  rw [show 3*k+2=(3*k+1)+1 by omega,ones_add] at H
  simpa only [List.append_assoc,show O 1 = [true] by rfl,List.cons_append,List.nil_append] using H

theorem clear00 (k : Nat) (R : List Bool) :
    run0 table (4+(3*k+2)) (A k true (false::false::R)) =
      some (C (O (3*k+1) ++ true::false::true::R)) := by
  have h : run0 table 4 (A k true (false::false::R)) =
      some ⟨2,O (3*k+2) ++ [false],false::true::R⟩ := by rfl
  have H := join0 h (sweep (3*k+2) (false::true::R))
  rw [show 3*k+2=(3*k+1)+1 by omega,ones_add] at H
  simpa only [List.append_assoc,show O 1 = [true] by rfl,List.cons_append,List.nil_append] using H

theorem advance (k : Nat) (x : Bool) (R : List Bool) :
    run0 table 3 (A k true (false::true::x::R)) = some (A (k+1) x R) := by
  have hp : O (3*(k+1)+1) = [true,true,true] ++ O (3*k+1) := by
    rw [show 3*(k+1)+1=3+(3*k+1) by omega,ones_add]
    rfl
  unfold A
  rw [hp]
  rfl

def carryCost : Nat → Nat
  | 0 => 2
  | k+1 => carryCost k + (5+(3*k+1)) + carryCost k +
      (2+(3*k+2)) + carryCost k + (4+(3*k+2)) + carryCost k + 3

/-- Four states of a digit, then restore the three-cell prefix and advance. -/
theorem carry (k : Nat) (x : Bool) (R : List Bool) :
    run0 table (carryCost k) (C (O (3*k+1) ++ x::R)) = some (A k x R) := by
  induction k generalizing x R with
  | zero => rfl
  | succ k ih =>
    have h1 := ih true (true::true::x::R)
    have h2 := clear11 k (x::R)
    have h3 := ih false (true::false::x::R)
    have h4 := clear10 k (x::R)
    have h5 := ih true (false::false::x::R)
    have h6 := clear00 k (x::R)
    have h7 := ih true (false::true::x::R)
    have h8 := advance k x R
    have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8
    have hp : O (3*(k+1)+1) = O (3*k+1) ++ [true,true,true] := by
      rw [show 3*(k+1)+1=(3*k+1)+3 by omega,ones_add]
      rfl
    simpa only [carryCost,hp,List.append_assoc,List.cons_append,List.nil_append] using H

theorem blankFirst (k : Nat) :
    run0 table (4+(3*k+2)) (A k true []) =
      some (C (O (3*k+1) ++ [true,false,true])) := by
  have h : run0 table 4 (A k true []) =
      some ⟨2,O (3*k+2) ++ [false],[false,true]⟩ := by rfl
  have H := join0 h (sweep (3*k+2) [false,true])
  rw [show 3*k+2=(3*k+1)+1 by omega,ones_add] at H
  simpa only [List.append_assoc,show O 1 = [true] by rfl,List.cons_append,List.nil_append] using H

theorem advanceBlank (k : Nat) :
    run0 table 3 (A k true [false,true]) = some (A (k+1) false []) := by
  have hp : O (3*(k+1)+1) = [true,true,true] ++ O (3*k+1) := by
    rw [show 3*(k+1)+1=3+(3*k+1) by omega,ones_add]
    rfl
  unfold A
  rw [hp]
  rfl

theorem extend (k : Nat) :
    run0 table (5+(3*k+5)) (A k false []) =
      some (C (O (3*k+5))) := by
  have hp : O (3*k+5) = [true,true,true,true] ++ O (3*k+1) := by
    rw [show 3*k+5=4+(3*k+1) by omega,ones_add]
    rfl
  have h : run0 table 5 (A k false []) =
      some ⟨2,O (3*k+5) ++ [false],[]⟩ := by
    rw [hp]
    rfl
  simpa only [List.append_nil] using join0 h (sweep (3*k+5) [])

def family (n : Nat) : Z0 := C (O (3*(2*(n+1))+1) ++ [true])

def epochCost (n : Nat) : Nat :=
  let k := 2*(n+1)
  carryCost k+(4+(3*k+2))+carryCost k+3+(5+(3*(k+1)+5))

theorem growth (n : Nat) :
    run0 table (epochCost n) (family n) = some (family (n+1)) := by
  let k := 2*(n+1)
  have h1 := carry k true []
  have h2 := blankFirst k
  have h3 := carry k true [false,true]
  have h4 := advanceBlank k
  have h5 := extend (k+1)
  have hp : O (3*(k+1)+5) = O (3*(2*(n+1+1))+1) ++ [true] := by
    rw [show 3*(k+1)+5=3*(2*(n+1+1))+1+1 by dsimp [k]; omega,ones_add]
    rfl
  rw [hp] at h5
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) h5

theorem entry : run0 table 49 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 49 epochCost entry
    (by intro n; simp only [epochCost]; omega) growth m hm

#print axioms carry
#print axioms never
end BB6.Agent32Raw30OneLCOneRAOverlap
