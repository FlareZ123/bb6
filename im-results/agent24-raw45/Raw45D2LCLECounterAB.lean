import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LCLECounterAB
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table (v : Bool) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => if v then none else some (some ⟨true,true,1⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨false,!v,if v then 0 else 1⟩)
  | (4,true) => some (some ⟨false,false,5⟩)
  | (5,false) => some (some ⟨true,false,if v then 4 else 0⟩)
  | (5,true) => if v then some (some ⟨true,true,0⟩) else none
  | _ => none

def P : List Bool := [true,true,false]
def Z : List Bool := [false,false,false]
def I : List Bool := [false,false,true]
def tail (v : Bool) : List Bool := if v then [true,true,true,false,true,true,true] else [true,false]
def A (v : Bool) (n : Nat) (R : List Bool) : Z0 := ⟨3,[true,false]++rep P n++tail v,R⟩
def B (v : Bool) (n : Nat) (R : List Bool) : Z0 := ⟨3,[false,false]++rep P n++tail v,R⟩
def E (v : Bool) (n : Nat) (R : List Bool) : Z0 := ⟨4,[true,false]++rep P n++tail v,R⟩
private theorem put1 (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 3 (A v n (I++R)) = some (A v (n+1) R) := by rfl
private theorem put0 (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 3 (A v n (Z++R)) = some (B v (n+1) R) := by rfl
private theorem putBlank (v : Bool) (n : Nat) :
    run0 (table v) 3 (A v n []) = some (B v (n+1) []) := by rfl
private theorem enter (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 5 (B v (n+1) R) = some (E v n (I++R)) := by rfl

def packetCost (v : Bool) : Nat := if v then 7 else 5
private theorem packet (v : Bool) (L R : List Bool) :
    run0 (table v) (packetCost v) ⟨4,[true,false]++P++L,R⟩ =
      some ⟨4,[true,false]++L,Z++R⟩ := by cases v <;> rfl
private theorem sweep (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (packetCost v*n) (E v n R) = some (E v 0 (rep Z n++R)) := by
  simpa only [E,rep,List.nil_append,List.append_nil] using sweepL (table v) 4 [true,false] [] P Z (packetCost v) (packet v) n (tail v) R

def baseCost (v : Bool) : Nat := if v then 22 else 16
private theorem turn (v : Bool) (R : List Bool) :
    run0 (table v) (baseCost v) (E v 0 R) = some (A v 0 R) := by cases v <;> rfl
private theorem resetB (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (5+packetCost v*n+baseCost v) (B v (n+1) R) =
      some (A v 0 (rep Z n++I++R)) := by
  have h1 := enter v n R
  have h2 := sweep v n (I++R)
  have h3 := turn v (rep Z n++(I++R))
  simpa only [List.append_assoc] using join0 (join0 h1 h2) h3

def resetCost (v : Bool) (n : Nat) : Nat := 8+packetCost v*n+baseCost v
private theorem reset (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A v n (Z++R)) = some (A v 0 (rep Z n++I++R)) := by
  have H := join0 (put0 v n R) (resetB v n R)
  have e : 3+(5+packetCost v*n+baseCost v)=resetCost v n := by simp only [resetCost];omega
  simpa only [e] using H

def counterCost (v : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2*counterCost v n+resetCost v n+3
private theorem counter (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (counterCost v n) (A v 0 (rep Z n++R)) = some (A v n R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (Z++R)
    have e : rep Z (n+1)++R = rep Z n++(Z++R) := by rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := reset v n R
    have h3 : run0 (table v) (counterCost v n) (A v 0 (rep Z n++I++R)) = some (A v n (I++R)) := by
      simpa only [List.append_assoc] using ih (I++R)
    have h4 := put1 v n R
    have H := join0 (join0 (join0 h1 h2) h3) h4
    have t : counterCost v n+resetCost v n+counterCost v n+3=counterCost v (n+1) := by simp only [counterCost];omega
    simpa only [t] using H

def epoch (v : Bool) (n : Nat) : Nat := 5+packetCost v*n+baseCost v+counterCost v n+6
private theorem advance (v : Bool) (n : Nat) :
    run0 (table v) (epoch v n) (B v (n+1) []) = some (B v (n+2) []) := by
  have h1 := resetB v n []
  have h2 := counter v n I
  have h3 := put1 v n []
  have h4 := putBlank v (n+1)
  simp only [List.append_nil] at h1 h3
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have e : 5+packetCost v*n+baseCost v+counterCost v n+3+3=epoch v n := by simp only [epoch]
  simpa only [e] using H

def offset (v : Bool) : Nat := if v then 0 else 1
def phase (v : Bool) (n : Nat) : Z0 := B v (n+offset v+1) []
theorem growth (v : Bool) (n : Nat) : run0 (table v) (epoch v (n+offset v)) (phase v n) = some (phase v (n+1)) := by
  have e : n+offset v+2=n+1+offset v+1 := by omega
  simpa only [phase,e] using advance v (n+offset v)
theorem entryA : run0 (table false) 30 ⟨0,[],[]⟩ = some (phase false 0) := by rfl
theorem entryB : run0 (table true) 50 ⟨0,[],[]⟩ = some (phase true 0) := by rfl
theorem neverA (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never_of_growth _ (phase false) 30 (fun n=>epoch false (n+offset false)) entryA (fun n=>by simp only [epoch];omega) (growth false) m hm
theorem neverB (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never_of_growth _ (phase true) 50 (fun n=>epoch true (n+offset true)) entryB (fun n=>by simp only [epoch];omega) (growth true) m hm
#print axioms counter
#print axioms growth
#print axioms neverA
#print axioms neverB
end BB6.Agent24Raw45D2LCLECounterAB
