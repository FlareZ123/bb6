import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LDLECounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent24Raw45CounterPump

def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,true,5⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,3⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,true) => some (some ⟨false,true,0⟩)
  | (5,false) => some (some ⟨false,true,2⟩)
  | (5,true) => some (some ⟨false,true,1⟩)
  | _ => none

def P : List Bool := [false,false,false]
def Z : List Bool := [true,true,true]
def I : List Bool := [true,false,true]
def A (n : Nat) (R : List Bool) : Z0 := ⟨0,[true,false]++rep P n++[true,true],R⟩
private theorem put1 (n : Nat) (R : List Bool) :
    run0 table 5 (A n (I++R)) = some (A (n+1) R) := by rfl
private theorem packet (L R : List Bool) :
    run0 table 3 ⟨3,P++L,R⟩ = some ⟨3,L,Z++R⟩ := by rfl
private theorem sweep (n : Nat) (R : List Bool) :
    run0 table (3*n) ⟨3,rep P n++[true,true],R⟩ = some ⟨3,[true,true],rep Z n++R⟩ := by
  simpa only [List.nil_append] using sweepL table 3 [] [] P Z 3 packet n [true,true] R
private theorem turn (R : List Bool) :
    run0 table 6 ⟨3,[true,true],[true,true]++R⟩ = some (A 0 R) := by rfl
private theorem commute (n : Nat) : [true]++rep Z n=rep Z n++[true] := by
  simpa only [Z,List.cons_append,List.nil_append] using rotate true [true,true] n
private theorem reset (n : Nat) (R : List Bool) :
    run0 table (3*n+12) (A n (Z++R)) = some (A 0 (rep Z n++I++R)) := by
  have h1 : run0 table 3 (A n (Z++R)) =
      some ⟨3,rep P (n+1)++[true,true],[false,true]++R⟩ := by rfl
  have h2 := sweep (n+1) ([false,true]++R)
  have h3 : run0 table 6 ⟨3,[true,true],rep Z (n+1)++([false,true]++R)⟩ =
      some (A 0 (rep Z n++I++R)) := by
    have h := turn ([true]++rep Z n++[false,true]++R)
    have e : [true]++rep Z n++[false,true]++R = rep Z n++I++R := by
      rw [commute];simp only [I,List.append_assoc];rfl
    rw [← e]
    simpa only [rep,Z,List.append_assoc,List.cons_append,List.nil_append] using h
  have H := join0 (join0 h1 h2) h3
  have e : 3+3*(n+1)+6=3*n+12 := by omega
  simpa only [e] using H
private theorem resetBlank (n : Nat) :
    run0 table (3*n+14) (A n []) = some (A 0 (rep Z (n+1))) := by
  have h1 : run0 table 5 (A n []) = some ⟨3,rep P (n+1)++[true,true],[true,true]⟩ := by rfl
  have h2 := sweep (n+1) [true,true]
  have h3 : run0 table 6 ⟨3,[true,true],rep Z (n+1)++[true,true]⟩ = some (A 0 (rep Z (n+1))) := by
    have h := turn (rep Z (n+1))
    have e : [true,true]++rep Z (n+1)=rep Z (n+1)++[true,true] := by
      have c := commute (n+1)
      calc
        _ = [true]++([true]++rep Z (n+1)) := by rfl
        _ = [true]++(rep Z (n+1)++[true]) := by rw [c]
        _ = ([true]++rep Z (n+1))++[true] := by rw [List.append_assoc]
        _ = _ := by rw [c,List.append_assoc];rfl
    rw [e] at h;exact h
  have H := join0 (join0 h1 h2) h3
  have e : 5+3*(n+1)+6=3*n+14 := by omega
  simpa only [e] using H

def phase (n : Nat) : Z0 := A (n+1) []
def epochCost (n : Nat) : Nat := 3*(n+1)+14+cost (fun k=>3*k+12) 5 (n+2)
theorem entry : run0 table 42 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epochCost n) (phase n) = some (phase (n+1)) := by
  have h1 := resetBlank (n+1)
  have h2 := counter table A Z I (fun k=>3*k+12) 5 reset put1 (n+2) []
  have H := join0 h1 (by simpa only [List.append_nil] using h2)
  exact H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 42 epochCost entry (fun n => by simp only [epochCost];omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2LDLECounter
