import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LCRECounterA
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,true,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true) => some (some ⟨true,true,0⟩)
  | (5,false) => some (some ⟨false,true,0⟩)
  | (5,true) => some (some ⟨false,false,5⟩)
  | _ => none

def O : List Bool := [true,true,true,true]
def Z : List Bool := [false,false,false,false]
def I : List Bool := [false,true,true,false]
def A (n : Nat) (R : List Bool) : Z0 := ⟨0,[false]++rep O n++[false],R⟩
private theorem put1 (n : Nat) (R : List Bool) :
    run0 table 4 (A n (I++R)) = some (A (n+1) R) := by rfl
private theorem packet (L R : List Bool) :
    run0 table 4 ⟨5,O++L,R⟩ = some ⟨5,L,Z++R⟩ := by rfl
private theorem erase (n : Nat) (R : List Bool) :
    run0 table (4*n) ⟨5,rep O n++[true,true,false],R⟩ =
      some ⟨5,[true,true,false],rep Z n++R⟩ := by
  simpa only [List.nil_append] using sweepL table 5 [] [] O Z 4 packet n [true,true,false] R
private theorem turn (R : List Bool) :
    run0 table 3 ⟨5,[true,true,false],R⟩ = some (A 0 ([false]++R)) := by rfl
private theorem commute (n : Nat) : [false]++rep Z n = rep Z n++[false] := by
  simpa only [Z,List.cons_append,List.nil_append] using rotate false [false,false,false] n
private theorem commuteO (n : Nat) : [true,true]++rep O n = rep O n++[true,true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [true,true]++(O++rep O n) = (O++rep O n)++[true,true]
    rw [← List.append_assoc [true,true] O (rep O n)]
    rw [show [true,true]++O = O++[true,true] by rfl,List.append_assoc O [true,true],ih,←List.append_assoc]
private theorem reset (n : Nat) (R : List Bool) :
    run0 table (4*n+12) (A n (Z++R)) = some (A 0 (rep Z n++I++R)) := by
  have h1 : run0 table 9 (A n (Z++R)) =
      some ⟨5,rep O n++[true,true,false],[true,true,false]++R⟩ := by
    have h : run0 table 9 (A n (Z++R)) =
        some ⟨5,[true,true]++rep O n++[false],[true,true,false]++R⟩ := by rfl
    rw [commuteO n, List.append_assoc] at h
    exact h
  have h2 := erase n ([true,true,false]++R)
  have h3 : run0 table 3 ⟨5,[true,true,false],rep Z n++([true,true,false]++R)⟩ =
      some (A 0 (rep Z n++I++R)) := by
    have h := turn (rep Z n++([true,true,false]++R))
    have he : [false]++(rep Z n++([true,true,false]++R)) = rep Z n++I++R := by
      rw [← List.append_assoc,commute]; simp only [I,List.append_assoc]; rfl
    rw [he] at h
    exact h
  have h := join0 (join0 h1 h2) h3
  have he : 9+4*n+3=4*n+12 := by omega
  simpa only [he] using h

def counterCost : Nat → Nat
  | 0 => 0
  | n+1 => 2*counterCost n+4*n+16
private theorem counter (n : Nat) (R : List Bool) :
    run0 table (counterCost n) (A 0 (rep Z n++R)) = some (A n R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Z++R)
    have e : rep Z (n+1)++R = rep Z n++(Z++R) := by
      rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := reset n R
    have h3 : run0 table (counterCost n) (A 0 (rep Z n++I++R)) = some (A n (I++R)) := by
      simpa only [List.append_assoc] using ih (I++R)
    have h4 := put1 n R
    have H := join0 (join0 (join0 h1 h2) h3) h4
    have t : counterCost n+(4*n+12)+counterCost n+4=counterCost (n+1) := by simp only [counterCost];omega
    simpa only [t] using H
private theorem resetBlank (n : Nat) :
    run0 table (4*n+12) (A n []) = some (A 0 (rep Z n++[false,true,true])) := by
  have h1 : run0 table 9 (A n []) = some ⟨5,rep O n++[true,true,false],[true,true]⟩ := by
    have h : run0 table 9 (A n []) = some ⟨5,[true,true]++rep O n++[false],[true,true]⟩ := by rfl
    rw [commuteO n, List.append_assoc] at h
    exact h
  have h2 := erase n [true,true]
  have h3 : run0 table 3 ⟨5,[true,true,false],rep Z n++[true,true]⟩ =
      some (A 0 (rep Z n++[false,true,true])) := by
    have h := turn (rep Z n++[true,true])
    rw [← List.append_assoc,commute,List.append_assoc] at h
    exact h
  have h := join0 (join0 h1 h2) h3
  have he : 9+4*n+3=4*n+12 := by omega
  simpa only [he] using h
private theorem finish (n : Nat) :
    run0 table 4 (A n [false,true,true]) = some (A (n+1) []) := by rfl

def phase (n : Nat) : Z0 := A (n+1) []
def epochCost (n : Nat) : Nat := 4*(n+1)+16+counterCost (n+1)
theorem entry : run0 table 16 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 table (epochCost n) (phase n) = some (phase (n+1)) := by
  have h1 := resetBlank (n+1)
  have h2 := counter (n+1) [false,true,true]
  have h3 := finish (n+1)
  have H := join0 (join0 h1 h2) h3
  have e : 4*(n+1)+12+counterCost (n+1)+4=epochCost n := by simp only [epochCost];omega
  simpa only [e,phase] using H

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table phase 16 epochCost entry (fun n => by simp only [epochCost];omega) growth m hm
#print axioms counter
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2LCRECounterA
