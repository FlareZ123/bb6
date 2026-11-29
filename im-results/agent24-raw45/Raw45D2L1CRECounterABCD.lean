import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2L1CRECounterABCD
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent24Raw45CounterPump

def table (v : Fin 4) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,false,5⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,true,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,true) => some (some ⟨true,true,0⟩)
  | (5,false) => some (some ⟨false,true,⟨v.val,by omega⟩⟩)
  | (5,true) => some (some ⟨true,false,5⟩)
  | _ => none

def Z : List Bool := [true,true]
def I : List Bool := [true,false]
def A (n : Nat) (R : List Bool) : Z0 := ⟨0,[false]++rep Z (n+1)++[false],R⟩
def Q (n : Nat) (R : List Bool) : Z0 := ⟨0,[true]++rep Z (n+1)++[false],R⟩
def turnCost (v : Fin 4) : Nat := if v.val < 2 then 7 else if v.val = 2 then 3 else 5
private theorem put1 (v : Fin 4) (n : Nat) (R : List Bool) :
    run0 (table v) 4 (A n (I++R)) = some (A (n+1) R) := by rfl
private theorem put0 (v : Fin 4) (n : Nat) (R : List Bool) :
    run0 (table v) 4 (A n (Z++R)) = some (Q (n+1) R) := by rfl
private theorem packet (v : Fin 4) (L R : List Bool) :
    run0 (table v) 2 ⟨5,Z++L,R⟩ = some ⟨5,L,Z++R⟩ := by rfl
private theorem sweep (v : Fin 4) (n : Nat) (R : List Bool) :
    run0 (table v) (2*n) ⟨5,rep Z n++[false],R⟩ = some ⟨5,[false],rep Z n++R⟩ := by
  simpa only [List.nil_append] using sweepL (table v) 5 [] [] Z Z 2 (packet v) n [false] R
private theorem turn (v : Fin 4) (b : Bool) (R : List Bool) :
    run0 (table v) (turnCost v) ⟨5,[false],Z++[b]++R⟩ = some ⟨0,[b,true,true,false],R⟩ := by
  have hv : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> cases b <;> rfl
private theorem commute (n : Nat) : [true]++rep Z n=rep Z n++[true] := by
  simpa only [Z,List.cons_append,List.nil_append] using rotate true [true] n
private theorem qbase (v : Fin 4) (R : List Bool) :
    run0 (table v) (3+turnCost v) (Q 0 R) = some (A 0 R) := by
  have h1 : run0 (table v) 3 (Q 0 R) = some ⟨5,[false],Z++[false]++R⟩ := by rfl
  exact join0 h1 (turn v false R)
private theorem qreset (v : Fin 4) (n : Nat) (R : List Bool) :
    run0 (table v) (1+2*(n+2)+turnCost v) (Q (n+1) R) = some (Q 0 (rep Z n++I++R)) := by
  have h1 : run0 (table v) 1 (Q (n+1) R) = some ⟨5,rep Z (n+2)++[false],[false]++R⟩ := by rfl
  have h2 := sweep v (n+2) ([false]++R)
  have e : [true]++rep Z n++[false]++R = rep Z n++I++R := by
    rw [commute];simp only [I,List.append_assoc];rfl
  have h3 : run0 (table v) (turnCost v) ⟨5,[false],rep Z (n+2)++([false]++R)⟩ = some (Q 0 (rep Z n++I++R)) := by
    have h := turn v true ([true]++rep Z n++[false]++R)
    have h4 : Z++[true]++([true]++rep Z n++[false]++R) = rep Z (n+2)++([false]++R) := by simp only [rep,Z,List.append_assoc,List.cons_append,List.nil_append]
    rw [h4,e] at h
    exact h
  exact join0 (join0 h1 h2) h3

def resetCost (v : Fin 4) (n : Nat) : Nat := 2*n+12+2*turnCost v
private theorem reset (v : Fin 4) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A n (Z++R)) = some (A 0 (rep Z n++I++R)) := by
  have H := join0 (join0 (put0 v n R) (qreset v n R)) (qbase v (rep Z n++I++R))
  have e : 4+(1+2*(n+2)+turnCost v)+(3+turnCost v)=resetCost v n := by simp only [resetCost];omega
  simpa only [e] using H
private theorem outer (v : Fin 4) (n : Nat) :
    run0 (table v) (11+2*(n+2)+turnCost v+3+turnCost v) (A n [false]) = some (A 0 (rep Z (n+1)++[false])) := by
  have h1 : run0 (table v) 10 (A n [false]) = some ⟨5,[true]++rep Z (n+2)++[false],[false]⟩ := by rfl
  have h2 : run0 (table v) 1 ⟨5,[true]++rep Z (n+2)++[false],[false]⟩ = some ⟨5,rep Z (n+2)++[false],[true,false]⟩ := by rfl
  have h3 := sweep v (n+2) [true,false]
  have h4 : run0 (table v) (turnCost v) ⟨5,[false],rep Z (n+2)++[true,false]⟩ = some (Q 0 (rep Z (n+1)++[false])) := by
    have h := turn v true (rep Z (n+1)++[false])
    have e : rep Z (n+2)++[true,false] = Z++[true]++(rep Z (n+1)++[false]) := by
      have g := commute (n+1)
      calc
        _ = Z++(rep Z (n+1)++([true]++[false])) := by simp only [rep,List.append_assoc];rfl
        _ = Z++([true]++(rep Z (n+1)++[false])) := by rw [←List.append_assoc (rep Z (n+1)) [true],←g,List.append_assoc]
        _ = _ := by simp only [List.append_assoc]
    rw [e];exact h
  have H := join0 (join0 (join0 (join0 h1 h2) h3) h4) (qbase v (rep Z (n+1)++[false]))
  have e : 10+1+2*(n+2)+turnCost v+(3+turnCost v)=11+2*(n+2)+turnCost v+3+turnCost v := by omega
  simpa only [e] using H

def phase (n : Nat) : Z0 := A n [false]
def entryCost (v : Fin 4) : Nat := if v.val < 2 then 30 else if v.val = 2 then 22 else 26
def epoch (v : Fin 4) (n : Nat) : Nat := 11+2*(n+2)+turnCost v+3+turnCost v+cost (resetCost v) 4 (n+1)
theorem entry (v : Fin 4) : run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (phase 0) := by
  have hv : v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> rfl
theorem growth (v : Fin 4) (n : Nat) : run0 (table v) (epoch v n) (phase n) = some (phase (n+1)) := by
  exact join0 (outer v n) (counter (table v) A Z I (resetCost v) 4 (reset v) (put1 v) (n+1) [false])
theorem never (v : Fin 4) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) phase (entryCost v) (epoch v) (entry v) (fun n=>by simp only [epoch];omega) (growth v) m hm
theorem neverA (m : Machine) (hm : compatible (table 0) m) : NeverHalts m := never 0 m hm
theorem neverB (m : Machine) (hm : compatible (table 1) m) : NeverHalts m := never 1 m hm
theorem neverC (m : Machine) (hm : compatible (table 2) m) : NeverHalts m := never 2 m hm
theorem neverD (m : Machine) (hm : compatible (table 3) m) : NeverHalts m := never 3 m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2L1CRECounterABCD
