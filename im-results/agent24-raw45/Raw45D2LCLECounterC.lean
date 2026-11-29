import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LCLECounterC
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,true,5⟩)
  | (4,true) => some (some ⟨true,false,0⟩)
  | (5,false) => some (some ⟨false,true,5⟩)
  | (5,true) => some (some ⟨true,false,4⟩)
  | _ => none

def Z : List Bool := [false,false]
def I : List Bool := [true,false]
def A (n : Nat) (L : List Bool) : Z0 := ⟨0,[false]++L,[true]++rep Z n++[true]⟩
private theorem commute (n : Nat) : [false]++rep Z n=rep Z n++[false] := by
  simpa only [Z,List.cons_append,List.nil_append] using rotate false [false] n
private theorem put1 (n : Nat) (L : List Bool) :
    run0 table 4 (A n (I++L)) = some (A (n+1) L) := by rfl
private theorem packet (L R : List Bool) :
    run0 table 2 ⟨5,[false]++L,Z++R⟩ = some ⟨5,[false]++Z++L,R⟩ := by rfl
private theorem sweep (n : Nat) (L : List Bool) :
    run0 table (2*n) ⟨5,[false]++L,rep Z n++[true]⟩ =
      some ⟨5,[false]++rep Z n++L,[true]⟩ := by
  simpa only [List.nil_append] using sweepR table 5 [false] [] Z Z 2 packet n L [true]
private theorem turn (L : List Bool) :
    run0 table 5 ⟨5,[false]++L,[true]⟩ = some ⟨0,L,[true,true]⟩ := by rfl
private theorem enter (n : Nat) (L : List Bool) :
    run0 table 5 (A n (Z++L)) = some ⟨5,[false,false,true,false]++L,rep Z n++[true]⟩ := by rfl
private theorem reset (n : Nat) (L : List Bool) :
    run0 table (2*n+10) (A n (Z++L)) = some (A 0 (rep Z n++I++L)) := by
  have h1 := enter n L
  have h2 := sweep n ([false,true,false]++L)
  have h3 := turn (rep Z n++([false,true,false]++L))
  have e : rep Z n++([false,true,false]++L) = [false]++(rep Z n++I++L) := by
    rw [show [false,true,false] = [false]++I by rfl,List.append_assoc [false] I,←List.append_assoc (rep Z n) [false],←commute];simp only [List.append_assoc]
  have h := join0 (join0 h1 h2) h3
  rw [e] at h
  have H := h
  have t : 5+2*n+5=2*n+10 := by omega
  rw [t] at H
  exact H

def counterCost : Nat → Nat
  | 0 => 0
  | n+1 => 2*counterCost n+2*n+14
private theorem counter (n : Nat) (L : List Bool) :
    run0 table (counterCost n) (A 0 (rep Z n++L)) = some (A n L) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Z++L)
    have e : rep Z (n+1)++L = rep Z n++(Z++L) := by rw [←List.append_assoc,rep_snoc];rfl
    rw [←e] at h1
    have h2 := reset n L
    have h3 : run0 table (counterCost n) (A 0 (rep Z n++I++L)) = some (A n (I++L)) := by
      simpa only [List.append_assoc] using ih (I++L)
    have h4 := put1 n L
    have H := join0 (join0 (join0 h1 h2) h3) h4
    have t : counterCost n+(2*n+10)+counterCost n+4=counterCost (n+1) := by simp only [counterCost];omega
    simpa only [t] using H

def phase (n : Nat) : Z0 := ⟨0,[],[true]++rep Z (n+1)++[true]⟩
private theorem outerEnter (n : Nat) : run0 table 5 (phase n) =
    some ⟨5,[false,false,true],rep Z (n+1)++[true]⟩ := by rfl
private theorem outerReset (n : Nat) : run0 table (2*(n+1)+10) (phase n) =
    some (A 0 (rep Z (n+1)++[true])) := by
  have h1 := outerEnter n
  have h2 := sweep (n+1) [false,true]
  have h3 := turn (rep Z (n+1)++[false,true])
  have e : rep Z (n+1)++[false,true] = [false]++(rep Z (n+1)++[true]) := by
    rw [show [false,true]=[false]++[true] by rfl,←List.append_assoc,←commute,List.append_assoc]
  have h := join0 (join0 h1 h2) h3
  rw [e] at h
  have H := h
  have t : 5+2*(n+1)+5=2*(n+1)+10 := by omega
  rw [t] at H
  exact H
private theorem finish (n : Nat) : run0 table 4 (A (n+1) [true]) = some (phase (n+1)) := by rfl

def epoch (n : Nat) : Nat := 2*(n+1)+14+counterCost (n+1)
theorem entry : run0 table 9 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epoch n) (phase n) = some (phase (n+1)) := by
  have H := join0 (join0 (outerReset n) (counter (n+1) [true])) (finish n)
  have e : 2*(n+1)+10+counterCost (n+1)+4=epoch n := by simp only [epoch];omega
  simpa only [e] using H
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth _ phase 9 epoch entry (fun n=>by simp only [epoch];omega) growth m hm
#print axioms counter
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2LCLECounterC
