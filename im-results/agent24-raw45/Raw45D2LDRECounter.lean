import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LDRECounter
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent24Raw45CounterPump

def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,3⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,true,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true) => some (some ⟨true,true,0⟩)
  | (5,false) => some (some ⟨false,true,0⟩)
  | (5,true) => some (some ⟨false,false,5⟩)
  | _ => none

def O : List Bool := [true,true,true,true,true]
def Z : List Bool := [false,false,false,false,false]
def I : List Bool := [false,false,false,true,false]
def A (n : Nat) (R : List Bool) : Z0 := ⟨0,[false]++rep O n++[false],R⟩
private theorem put1 (n : Nat) (R : List Bool) :
    run0 table 11 (A n (I++R)) = some (A (n+1) R) := by rfl
private theorem packet (L R : List Bool) :
    run0 table 5 ⟨5,O++L,R⟩ = some ⟨5,L,Z++R⟩ := by rfl
private theorem erase (n : Nat) (R : List Bool) :
    run0 table (5*n) ⟨5,rep O n++[false],R⟩ = some ⟨5,[false],rep Z n++R⟩ := by
  simpa only [List.nil_append] using sweepL table 5 [] [] O Z 5 packet n [false] R
private theorem turn (R : List Bool) :
    run0 table 1 ⟨5,[false],[false]++R⟩ = some (A 0 R) := by rfl
private theorem commute (n : Nat) : [false]++rep Z n=rep Z n++[false] := by
  simpa only [Z,List.cons_append,List.nil_append] using rotate false [false,false,false,false] n
private theorem reset (n : Nat) (R : List Bool) :
    run0 table (5*n+16) (A n (Z++R)) = some (A 0 (rep Z n++I++R)) := by
  have h1 : run0 table 15 (A n (Z++R)) =
      some ⟨5,rep O n++[false],[false,false,false,false,true,false]++R⟩ := by rfl
  have h2 := erase n ([false,false,false,false,true,false]++R)
  have h3 : run0 table 1 ⟨5,[false],rep Z n++([false,false,false,false,true,false]++R)⟩ =
      some (A 0 (rep Z n++I++R)) := by
    have h := turn (rep Z n++I++R)
    have e : [false]++(rep Z n++I++R) = rep Z n++([false,false,false,false,true,false]++R) := by
      rw [← List.append_assoc,← List.append_assoc,commute];simp only [I,List.append_assoc];rfl
    rw [e] at h;exact h
  have H := join0 (join0 h1 h2) h3
  have e : 15+5*n+1=5*n+16 := by omega
  simpa only [e] using H
private theorem resetBlank (n : Nat) :
    run0 table (5*n+16) (A n []) = some (A 0 (rep Z n++[false,false,false,true])) := by
  have h1 : run0 table 15 (A n []) = some ⟨5,rep O n++[false],[false,false,false,false,true]⟩ := by rfl
  have h2 := erase n [false,false,false,false,true]
  have h3 : run0 table 1 ⟨5,[false],rep Z n++[false,false,false,false,true]⟩ =
      some (A 0 (rep Z n++[false,false,false,true])) := by
    have h := turn (rep Z n++[false,false,false,true])
    rw [← List.append_assoc,commute,List.append_assoc] at h
    exact h
  have H := join0 (join0 h1 h2) h3
  have e : 15+5*n+1=5*n+16 := by omega
  simpa only [e] using H
private theorem finish (n : Nat) :
    run0 table 11 (A n [false,false,false,true]) = some (A (n+1) []) := by rfl

def phase (n : Nat) : Z0 := A (n+1) []
def epochCost (n : Nat) : Nat := 5*(n+1)+27+cost (fun k=>5*k+16) 11 (n+1)
theorem entry : run0 table 27 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epochCost n) (phase n) = some (phase (n+1)) := by
  have h1 := resetBlank (n+1)
  have h2 := counter table A Z I (fun k=>5*k+16) 11 reset put1 (n+1) [false,false,false,true]
  have h3 := finish (n+1)
  have H := join0 (join0 h1 h2) h3
  have e : 5*(n+1)+16+cost (fun k=>5*k+16) 11 (n+1)+11=epochCost n := by simp only [epochCost];omega
  simpa only [e,phase] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 27 epochCost entry (fun n => by simp only [epochCost];omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2LDRECounter
