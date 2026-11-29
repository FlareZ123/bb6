import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A0REThreefold
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB0RE_1RC1RA_0RD0RC_1LD1RB_1LF0LA_1LE---
    Candidate original-source proof of an exact nested ternary growth mechanism. -/
def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,true,2⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true) => some (some ⟨false,false,0⟩)
  | (5,false) => some (some ⟨true,false,4⟩)
  | _ => none

def I : List Bool := [true]
def O : List Bool := [false]
def P : List Bool := [true,true]
def C (k j : Nat) : Z0 := ⟨2,[true]++rep O k++rep I (j+1),[]⟩

private theorem packetD (L R : List Bool) :
    run0 table 1 ⟨3,O++L,R⟩ = some ⟨3,L,I++R⟩ := by rfl
private theorem packetC (L R : List Bool) :
    run0 table 1 ⟨2,[true]++L,I++R⟩ =
      some ⟨2,[true]++O++L,R⟩ := by rfl
private theorem toD (k j : Nat) :
    run0 table 2 (C (k+1) j) =
      some ⟨3,rep O (k+4)++rep I (j+1),[]⟩ := by rfl
private theorem drainD (k j : Nat) :
    run0 table (k+4) ⟨3,rep O (k+4)++rep I (j+1),[]⟩ =
      some ⟨3,rep I (j+1),rep I (k+4)⟩ := by
  simpa only [List.nil_append,List.append_nil,Nat.one_mul] using
    sweepL table 3 [] [] O I 1 packetD (k+4) (rep I (j+1)) []
private theorem transfer (k j : Nat) :
    run0 table 6 ⟨3,rep I (j+1),rep I (k+4)⟩ =
      some ⟨2,[true]++rep I (j+4),rep I k⟩ := by rfl
private theorem fillC (k j : Nat) :
    run0 table k ⟨2,[true]++rep I (j+4),rep I k⟩ =
      some (C k (j+3)) := by
  simpa only [C,List.nil_append,List.append_nil,Nat.one_mul] using
    sweepR table 2 [true] [] I O 1 packetC k (rep I (j+4)) []

theorem inner (k j : Nat) :
    run0 table (2*k+12) (C (k+1) j) = some (C k (j+3)) := by
  have H := join0 (join0 (join0 (toD k j) (drainD k j)) (transfer k j)) (fillC k j)
  have e : 2+(k+4)+6+k = 2*k+12 := by omega
  simpa only [e] using H

def innerCost : Nat → Nat
  | 0 => 0
  | k+1 => 2*k+12+innerCost k

theorem finish (k j : Nat) :
    run0 table (innerCost k) (C k j) = some (C 0 (j+3*k)) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have H := join0 (inner k j) (ih (j+3))
    have e : j+3+3*k = j+3*(k+1) := by omega
    simpa only [innerCost,e] using H

private theorem pair (n : Nat) : rep I (2*n) = rep P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change true :: true :: rep [true] (2*n) =
      true :: true :: rep [true,true] n
    exact congrArg (fun xs => true :: true :: xs) ih

private theorem prelude (L : List Bool) :
    run0 table 20 ⟨2,[true,true]++L,[]⟩ =
      some ⟨0,[true,true,true,true]++L,[false,true,true]⟩ := by rfl
private theorem toA (n : Nat) :
    run0 table 20 (C 0 (2*n)) =
      some ⟨0,rep P (n+2),[false,true,true]⟩ := by
  have H := prelude (rep I (2*n))
  simpa only [C,rep,I,P,O,List.nil_append,List.cons_append,List.append_assoc,
    pair] using H

private theorem packetA (L R : List Bool) :
    run0 table 4 ⟨0,P++L,[false]++R⟩ =
      some ⟨0,L,[false]++P++R⟩ := by rfl
private theorem drainA (n : Nat) :
    run0 table (4*(n+2)) ⟨0,rep P (n+2),[false,true,true]⟩ =
      some ⟨0,[],[false,true]++rep I (2*n+5)⟩ := by
  have H := sweepL table 0 [] [false] P P 4 packetA (n+2) [] P
  have e : rep P (n+2)++P = rep P (n+3) := by
    rw [rep_snoc]; rfl
  have f : rep P (n+3) = [true]++rep I (2*n+5) := by
    rw [← pair]
    have h : 2*(n+3)=2*n+6 := by omega
    rw [h]
    rfl
  have htail : rep P (n+2) ++ [true,true] = [true] ++ rep I (2*n+5) := by
    change rep P (n+2) ++ P = [true] ++ rep I (2*n+5)
    rw [e,f]
  rw [htail] at H
  simpa only [List.cons_append] using H

private theorem enterC (R : List Bool) :
    run0 table 2 ⟨0,[],[false,true]++R⟩ =
      some ⟨2,[true,true,true],R⟩ := by rfl
private theorem expandC (n : Nat) :
    run0 table (2*n+5) ⟨2,[true,true,true],rep I (2*n+5)⟩ =
      some (C (2*n+5) 1) := by
  simpa only [C,rep,I,O,List.nil_append,List.append_nil,List.append_assoc,
    List.cons_append,Nat.one_mul] using
    sweepR table 2 [true] [] I O 1 packetC (2*n+5) [true,true] []

def epochCost (n : Nat) : Nat :=
  20+4*(n+2)+2+(2*n+5)+innerCost (2*n+5)

theorem epoch (n : Nat) :
    run0 table (epochCost n) (C 0 (2*n)) =
      some (C 0 (2*(3*n+8))) := by
  have h := join0 (join0 (join0 (toA n) (drainA n))
    (enterC (rep I (2*n+5)))) (expandC n)
  have H := join0 h (finish (2*n+5) 1)
  have e : 1+3*(2*n+5) = 2*(3*n+8) := by omega
  simpa only [epochCost,e] using H

def width : Nat → Nat
  | 0 => 5
  | n+1 => 3*width n+8
def phase (n : Nat) : Z0 := C 0 (2*width n)
theorem entry : run0 table 62 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) :
    run0 table (epochCost (width n)) (phase n) = some (phase (n+1)) := by
  simpa only [phase,width] using epoch (width n)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 62 (fun n => epochCost (width n)) entry
    (fun n => by simp only [epochCost]; omega) growth m hm

#print axioms inner
#print axioms finish
#print axioms epoch
#print axioms never
end BB6.Agent24Raw45D2R1A0REThreefold
