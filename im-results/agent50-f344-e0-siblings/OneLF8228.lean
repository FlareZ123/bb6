import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent50OneLF8228
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,true,2⟩)
  | 1,false => some (some ⟨false,false,0⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨true,false,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,false,3⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨true,false,1⟩)
  | _,_ => none

-- A puts the scanned cell in the right word, E puts it in the left word.
def A (L R : List Bool) : Z0 := ⟨0,R.headD false::L,R.tail⟩
def E (L R : List Bool) : Z0 := ⟨4,L,R⟩

theorem first : run0 table 5 ⟨0,[],[]⟩ = some (E [] [true,true]) := by decide

theorem rule0 (L R : List Bool) :
    run0 table 3 (A (L) ([true,true,true]++R)) =
      some (A ([false,true,false]++L) (R)) := by
  cases L <;> cases R <;> rfl
theorem rule1 (L R : List Bool) :
    run0 table 2 (A (L) ([false,true]++R)) =
      some (A ([false,true]++L) (R)) := by
  cases L <;> cases R <;> rfl
theorem rule2 (L R : List Bool) :
    run0 table 3 (A (L) ([true,false]++R)) =
      some (E (L) ([true,true]++R)) := by
  cases L <;> cases R <;> rfl
theorem rule3 (L R : List Bool) :
    run0 table 5 (A (L) ([false,false]++R)) =
      some (E (L) ([true,true]++R)) := by
  cases L <;> cases R <;> rfl
theorem rule4 (L R : List Bool) :
    run0 table 6 (A (L) ([true,true,false]++R)) =
      some (E ([false]++L) ([true,true]++R)) := by
  cases L <;> cases R <;> rfl
theorem rule5 (L R : List Bool) :
    run0 table 2 (E ([true,false]++L) (R)) =
      some (E (L) ([true,false]++R)) := by
  cases L <;> cases R <;> rfl
theorem rule6 (L R : List Bool) :
    run0 table 8 (E ([false,true,false,false]++L) (R)) =
      some (E (L) ([true,true,true,true]++R)) := by
  cases L <;> cases R <;> rfl
theorem rule7 (L R : List Bool) :
    run0 table 6 (E ([false,true,false,true]++L) (R)) =
      some (E (L) ([true,true,true,true]++R)) := by
  cases L <;> cases R <;> rfl
theorem rule8 (L R : List Bool) :
    run0 table 2 (E ([false,false]++L) (R)) =
      some (A ([true]++L) ([true]++R)) := by
  cases L <;> cases R <;> rfl
theorem rule9 (L R : List Bool) :
    run0 table 3 (E ([false,true,true]++L) (R)) =
      some (A ([false]++L) ([true,true]++R)) := by
  cases L <;> cases R <;> rfl
-- Explicit short words at implicit blank boundaries.
theorem shortA10 (L : List Bool) :
    run0 table 3 (A L [true]) = some (E L [true,true]) := by cases L <;> rfl
theorem shortA00 (L : List Bool) :
    run0 table 5 (A L []) = some (E L [true,true]) := by cases L <;> rfl
theorem shortA0 (L : List Bool) :
    run0 table 5 (A L [false]) = some (E L [true,true]) := by cases L <;> rfl
theorem shortA110 (L : List Bool) :
    run0 table 6 (A L [true,true]) = some (E (false::L) [true,true]) := by cases L <;> rfl
theorem shortE10 (R : List Bool) :
    run0 table 2 (E [true] R) = some (E [] ([true,false]++R)) := by cases R <;> rfl
theorem shortE0100a (R : List Bool) :
    run0 table 8 (E [false,true] R) = some (E [] ([true,true,true,true]++R)) := by cases R <;> rfl
theorem shortE0100b (R : List Bool) :
    run0 table 8 (E [false,true,false] R) = some (E [] ([true,true,true,true]++R)) := by cases R <;> rfl
theorem shortE00 (R : List Bool) :
    run0 table 2 (E [] R) = some (A [true] (true::R)) := by cases R <;> rfl
theorem shortE0 (R : List Bool) :
    run0 table 2 (E [false] R) = some (A [true] (true::R)) := by cases R <;> rfl

#print axioms first
#print axioms rule0
#print axioms rule1
#print axioms rule2
#print axioms rule3
#print axioms rule4
#print axioms rule5
#print axioms rule6
#print axioms rule7
#print axioms rule8
#print axioms rule9
#print axioms shortE00
-- Conditional translating pump: the authentic blank entry is still open.
theorem terminalPump (L : List Bool) :
    run0 table 43 (E ([false,false,true,false,true,true]++L) [true,true,true,true,true,false,true,true,true,true,true,true]) =
      some (E ([false,false,true,false,true,true,false,true,true]++L) [true,true,true,true,true,false,true,true,true,true,true,true]) := by rfl
#print axioms terminalPump
end BB6.Agent50OneLF8228
