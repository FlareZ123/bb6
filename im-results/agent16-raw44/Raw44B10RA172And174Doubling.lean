import SweepPumping
import WeightedTNF

set_option maxHeartbeats 0
namespace BB6.Agent16Raw44B10RA172And174
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay

-- Two distinct tables share the same two-level doubling transducer.
-- b=false: residual 172; b=true: residual 174. F0 is unqueried.
def table (b : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,0⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,1⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨b,false,5⟩)
  | 5,true => some (some ⟨true,!b,if b then 1 else 3⟩)
  | _,_ => none

def U : List Bool := [true,true,true]
def V : List Bool := [false,true,false]
def T : List Bool := [false,true,true]
def d (b : Bool) : Nat := if b then 4 else 6
def stage (j k : Nat) : Z0 := ⟨4,[false,false]++rep U j,rep V k++T⟩
def stage0 (j k : Nat) : Z0 := ⟨4,[false,false]++rep U j,rep V k⟩

theorem entry (b : Bool) :
    run0 (table b) (if b then 38 else 40) ⟨0,[],[]⟩ = some (stage 1 0) := by
  cases b <;> decide

theorem beginStage (b : Bool) (L R : List Bool) :
    run0 (table b) 7 ⟨4,[false,false]++L,V++R⟩ =
      some ⟨0,[false,false]++U++L,R⟩ := by cases b <;> rfl

theorem sweepA1 (b : Bool) (L R : List Bool) :
    run0 (table b) 3 ⟨0,[false]++L,V++R⟩ =
      some ⟨0,[false]++U++L,R⟩ := by cases b <;> rfl

theorem turnLast (b : Bool) (L : List Bool) :
    run0 (table b) 4 ⟨0,[false]++L,T⟩ = some ⟨4,U++L,[false]⟩ := by
  cases b <;> rfl

theorem consumeFirst (b : Bool) (L R : List Bool) :
    run0 (table b) (d b) ⟨4,U++L,R⟩ =
      some ⟨4,[false]++L,[false,true]++R⟩ := by cases b <;> rfl

theorem consume (b : Bool) (L R : List Bool) :
    run0 (table b) (d b+3) ⟨4,[false]++U++L,R⟩ =
      some ⟨4,[false]++L,V++R⟩ := by cases b <;> rfl

theorem turnEmpty (b : Bool) (L : List Bool) :
    run0 (table b) 8 ⟨0,[false]++L,[]⟩ =
      some ⟨4,[false]++L,T⟩ := by cases b <;> rfl

theorem first_half (b : Bool) (j k : Nat) :
    run0 (table b) (11+d b+(d b+6)*k) (stage j (k+1)) =
      some (stage0 (j+1) (k+1)) := by
  let L := [false]++rep U (j+1)
  have h1 := beginStage b (rep U j) (rep V k++T)
  have h2 := sweepR (table b) 0 [false] [] V U 3 (sweepA1 b) k L T
  have h3 := turnLast b (rep U k++L)
  have h4 := consumeFirst b (rep U k++L) [false]
  have h5 := sweepL (table b) 4 [false] [] U V (d b+3) (consume b)
    k L V
  simp only [L,rep,List.nil_append,List.append_assoc] at h1 h2 h3 h4 h5
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) h5
  rw [show 11+d b+(d b+6)*k = 7+3*k+4+d b+(d b+3)*k by
    simp only [Nat.add_mul]; omega]
  simpa only [stage,stage0,rep,List.append_assoc,rep_snoc] using H

theorem second_half (b : Bool) (j k : Nat) :
    run0 (table b) (15+(d b+6)*k) (stage0 j (k+1)) =
      some (stage (j+1) k) := by
  let L := [false]++rep U (j+1)
  have h1 := beginStage b (rep U j) (rep V k)
  have h2 := sweepR (table b) 0 [false] [] V U 3 (sweepA1 b) k L []
  have h3 := turnEmpty b (rep U k++L)
  have h4 := sweepL (table b) 4 [false] [] U V (d b+3) (consume b) k L T
  simp only [L,rep,List.nil_append,List.append_nil,List.append_assoc] at h1 h2 h3 h4
  have H := join0 (join0 (join0 h1 h2) h3) h4
  rw [show 15+(d b+6)*k = 7+3*k+8+(d b+3)*k by
    simp only [Nat.add_mul]; omega]
  simpa only [stage,stage0,rep,List.append_assoc] using H

def innerClock (b : Bool) (k : Nat) := 26+d b+2*(d b+6)*k

theorem advance (b : Bool) (j k : Nat) :
    run0 (table b) (innerClock b k) (stage j (k+1)) = some (stage (j+2) k) := by
  have H := join0 (first_half b j k) (second_half b (j+1) k)
  unfold innerClock
  rw [show 26+d b+2*(d b+6)*k =
      (11+d b+(d b+6)*k)+(15+(d b+6)*k) by
    simp only [Nat.add_mul,Nat.mul_add]; omega]
  exact H

def loopClock (b : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => innerClock b k + loopClock b k

theorem loop (b : Bool) (j k : Nat) :
    run0 (table b) (loopClock b k) (stage j k) = some (stage (j+2*k) 0) := by
  induction k generalizing j with
  | zero => simp [loopClock,run0]
  | succ k ih =>
    have H := join0 (advance b j k) (ih (j+2))
    simpa only [loopClock,show j+2+2*k=j+2*(k+1) by omega] using H

theorem base8 (b : Bool) (L : List Bool) :
    run0 (table b) 8 ⟨4,[false,false]++L,T⟩ =
      some ⟨4,[false]++U++L,[false]⟩ := by cases b <;> rfl

theorem finalStart (b : Bool) (R : List Bool) :
    run0 (table b) 7 ⟨4,[false],V++R⟩ =
      some ⟨0,[false,false]++U,R⟩ := by cases b <;> rfl

theorem finalTurn (b : Bool) (L : List Bool) :
    run0 (table b) 8 ⟨0,[false]++L,[false]⟩ =
      some ⟨4,[false]++L,T⟩ := by cases b <;> rfl

def finalClock (b : Bool) (j : Nat) := 8+(d b+3)*(j+1)+7+3*j+8+(d b+3)*j

theorem finish (b : Bool) (j : Nat) :
    run0 (table b) (finalClock b j) (stage j 0) = some (stage 1 j) := by
  have h1 := base8 b (rep U j)
  have h2 := sweepL (table b) 4 [false] [] U V (d b+3) (consume b)
    (j+1) [] [false]
  have h3 := finalStart b (rep V j++[false])
  have h4 := sweepR (table b) 0 [false] [] V U 3 (sweepA1 b)
    j ([false]++U) [false]
  have h5 := finalTurn b (rep U j++[false]++U)
  have h6 := sweepL (table b) 4 [false] [] U V (d b+3) (consume b)
    j ([false]++U) T
  simp only [rep,List.nil_append,List.append_nil,List.append_assoc] at h1 h2 h3 h4 h5 h6
  have H := join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6
  simpa only [stage,rep,List.nil_append,List.append_nil,List.append_assoc,finalClock] using H

def clock (b : Bool) (k : Nat) := loopClock b k + finalClock b (1+2*k)

theorem growth (b : Bool) (k : Nat) :
    run0 (table b) (clock b k) (stage 1 k) = some (stage 1 (2*k+1)) := by
  have H := join0 (loop b 1 k) (finish b (1+2*k))
  rw [show 2*k+1=1+2*k by omega]
  exact H

def parameter : Nat → Nat
  | 0 => 0
  | n+1 => 2*parameter n+1

theorem never (b : Bool) (m : Machine) (hm : compatible (table b) m) : NeverHalts m :=
  never_of_growth (table b) (fun n => stage 1 (parameter n))
    (if b then 38 else 40) (fun n => clock b (parameter n)) (entry b)
    (by intro n; unfold clock finalClock; omega)
    (by intro n; exact growth b (parameter n)) m hm

theorem never172 (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never false m hm
theorem never174 (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never true m hm

theorem cover (b : Bool) (B : Nat) : Cover (WeightedBound B) (table b) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never b m hm)

#print axioms growth
#print axioms never172
#print axioms never174
#print axioms cover
end BB6.Agent16Raw44B10RA172And174
