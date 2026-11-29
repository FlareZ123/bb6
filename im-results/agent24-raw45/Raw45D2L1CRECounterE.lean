import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2L1CRECounterE
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent24Raw45CounterPump

def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,false,5⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,true,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,true) => some (some ⟨true,true,0⟩)
  | (5,false) => some (some ⟨false,true,4⟩)
  | (5,true) => some (some ⟨true,false,5⟩)
  | _ => none

def Z : List Bool := [true,true]
def I : List Bool := [true,false]
def A (n : Nat) (R : List Bool) : Z0 := ⟨0,[false]++rep Z n++[true,false],R⟩
private theorem put1 (n : Nat) (R : List Bool) :
    run0 table 4 (A n (I++R)) = some (A (n+1) R) := by rfl
private theorem packet (L R : List Bool) :
    run0 table 2 ⟨5,Z++L,R⟩ = some ⟨5,L,Z++R⟩ := by rfl
private theorem sweep (n : Nat) (L R : List Bool) :
    run0 table (2*n) ⟨5,rep Z n++L,R⟩ = some ⟨5,L,rep Z n++R⟩ := by
  simpa only [List.nil_append] using sweepL table 5 [] [] Z Z 2 packet n L R
private theorem turn (R : List Bool) :
    run0 table 6 ⟨5,[false],Z++R⟩ = some (A 0 R) := by rfl
private theorem commute (n : Nat) : [true]++rep Z n=rep Z n++[true] := by
  simpa only [Z,List.cons_append,List.nil_append] using rotate true [true] n
private theorem reset (n : Nat) (R : List Bool) :
    run0 table (2*n+14) (A n (Z++R)) = some (A 0 (rep Z n++I++R)) := by
  have h1 : run0 table 5 (A n (Z++R)) = some ⟨5,[true]++rep Z (n+1)++[false],[false]++R⟩ := by
    have h : run0 table 5 (A n (Z++R)) = some ⟨5,Z++rep Z n++[true,false],[false]++R⟩ := by rfl
    have e : Z++rep Z n++[true,false] = [true]++rep Z (n+1)++[false] := by
      rw [show [true,false]=[true]++[false] by rfl,List.append_assoc Z (rep Z n),←List.append_assoc (rep Z n) [true],←commute];simp only [rep,Z,List.append_assoc];rfl
    rw [e] at h;exact h
  have h2 : run0 table 1 ⟨5,[true]++rep Z (n+1)++[false],[false]++R⟩ = some ⟨5,rep Z (n+1)++[false],I++R⟩ := by rfl
  have h3 := sweep (n+1) [false] (I++R)
  have h4 := turn (rep Z n++I++R)
  have H := join0 (join0 (join0 h1 h2) h3) (by simpa only [rep,List.append_assoc] using h4)
  have e : 5+1+2*(n+1)+6=2*n+14 := by omega
  simpa only [e,List.append_assoc] using H
private theorem outer (n : Nat) :
    run0 table (2*n+20) (A n [false]) = some (A 0 (rep Z (n+1)++[false])) := by
  have h1 : run0 table 10 (A n [false]) = some ⟨5,rep Z (n+2)++[false],[false]⟩ := by
    have h : run0 table 10 (A n [false]) = some ⟨5,[true,true,true]++rep Z n++[true,false],[false]⟩ := by rfl
    have e : [true,true,true]++rep Z n++[true,false] = rep Z (n+2)++[false] := by
      rw [show [true,false]=[true]++[false] by rfl,List.append_assoc [true,true,true] (rep Z n),←List.append_assoc (rep Z n) [true],←commute];simp only [rep,Z,List.append_assoc];rfl
    rw [e] at h;exact h
  have h2 := sweep (n+2) [false] [false]
  have h3 := turn (rep Z (n+1)++[false])
  have H := join0 (join0 h1 h2) (by simpa only [rep,List.append_assoc] using h3)
  have e : 10+2*(n+2)+6=2*n+20 := by omega
  simpa only [e,rep,List.append_assoc] using H

def phase (n : Nat) : Z0 := A (n+2) [false]
def epoch (n : Nat) : Nat := 2*(n+2)+20+cost (fun k=>2*k+14) 4 (n+3)
theorem entry : run0 table 101 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epoch n) (phase n) = some (phase (n+1)) := by
  have H := join0 (outer (n+2)) (counter table A Z I (fun k=>2*k+14) 4 reset put1 (n+3) [false])
  simpa only [phase,epoch,show n+1+2=n+3 by omega] using H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 101 epoch entry (fun n=>by simp only [epoch];omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2L1CRECounterE
