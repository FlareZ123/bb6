import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2RE1REDoubleCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45CounterPump

def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,false,2⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,true,4⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,2⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,true,5⟩)
  | (4,true) => some (some ⟨true,true,4⟩)
  | (5,false) => some (some ⟨true,false,0⟩)
  | _ => none

def Z : List Bool := [false,false]
def I : List Bool := [true,true]
def A (n : Nat) (R : List Bool) : Z0 :=
  ⟨4,R.headD false::(rep I n++[true,false,true,true]),R.tail⟩
private theorem put1 (n : Nat) (R : List Bool) :
    run0 table 2 (A n (I++R)) = some (A (n+1) R) := rfl
private theorem erasePacket (L R : List Bool) :
    run0 table 2 ⟨2,I++L,R⟩ = some ⟨2,L,Z++R⟩ := rfl
private theorem erase (n : Nat) (R : List Bool) :
    run0 table (2*n) ⟨2,rep I n++[true,false,true,true],R⟩ =
      some ⟨2,[true,false,true,true],rep Z n++R⟩ := by
  simpa only [List.nil_append] using
    sweepL table 2 [] [] I Z 2 erasePacket n [true,false,true,true] R
private theorem resetTail (n : Nat) (R : List Bool) :
    run0 table 7 ⟨2,[true,false,true,true],rep Z n++R⟩ =
      some (A 0 (rep Z n++R)) := by
  cases n with
  | zero => cases R <;> rfl
  | succ n => rfl

def resetCost (n : Nat) : Nat := 2*n+10
private theorem reset (n : Nat) (R : List Bool) :
    run0 table (resetCost n) (A n (Z++R)) = some (A 0 (rep Z n++I++R)) := by
  have h1 : run0 table 3 (A n (Z++R)) =
      some ⟨2,rep I n++[true,false,true,true],I++R⟩ := rfl
  have h2 := erase n (I++R)
  have h3 := resetTail n (I++R)
  have H := join0 (join0 h1 h2) h3
  simpa only [resetCost, List.append_assoc,show 3+2*n+7=2*n+10 by omega] using H
private theorem resetBlank (n : Nat) :
    run0 table (resetCost n) (A n []) = some (A 0 (rep Z n++I)) := by
  have h1 : run0 table 3 (A n []) =
      some ⟨2,rep I n++[true,false,true,true],I⟩ := rfl
  have H := join0 (join0 h1 (erase n I)) (resetTail n I)
  simpa only [resetCost,show 3+2*n+7=2*n+10 by omega] using H

def phase (n : Nat) : Z0 := A 0 (rep Z n++I)
def epoch (n : Nat) : Nat := cost resetCost 2 n+2+resetCost (n+1)
theorem entry : run0 table 18 ⟨0,[],[]⟩ = some (phase 0) := rfl
theorem growth (n : Nat) : run0 table (epoch n) (phase n) = some (phase (n+1)) := by
  have H := join0 (join0 (counter table A Z I resetCost 2 reset put1 n I) (put1 n [])) (resetBlank (n+1))
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 18 epoch entry (fun n => by simp only [epoch,resetCost];omega) growth m hm
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2RE1REDoubleCounter
