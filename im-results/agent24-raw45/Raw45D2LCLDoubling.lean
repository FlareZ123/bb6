import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LCLDoubling
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table (v : Bool) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,if v then 5 else 0⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,false,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,v,5⟩)
  | (4,true) => some (some ⟨true,false,2⟩)
  | (5,false) => if v then none else some (some ⟨false,true,0⟩)
  | (5,true) => if v then some (some ⟨true,true,0⟩) else none
  | _ => none

def P : List Bool := [true,true]
def tail (v : Bool) : List Bool := if v then [] else [false]
def A (v : Bool) (n : Nat) (R : List Bool) : Z0 := ⟨0,[false]++rep P (n+1)++tail v,R⟩
def B (v : Bool) (n : Nat) : Z0 := ⟨3,[false,false]++rep P (n+2)++tail v,[]⟩
private theorem commute (n : Nat) : [true]++rep P n=rep P n++[true] := by
  simpa only [P,List.cons_append,List.nil_append] using rotate true [true] n
private theorem pairs (n : Nat) : rep P n=rep [true] (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2*(n+1)=2*n+2 by omega]; simp only [rep,←ih,P];rfl
private theorem packetL (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨4,P++L,R⟩ = some ⟨4,L,P++R⟩ := by rfl
private theorem leftSweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (2*n) ⟨4,rep P n++L,R⟩ = some ⟨4,L,rep P n++R⟩ := by
  simpa only [List.nil_append] using sweepL (table v) 4 [] [] P P 2 (packetL v) n L R
private theorem packetR (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨0,[true]++L,P++R⟩ = some ⟨0,[true]++P++L,R⟩ := by cases v <;> rfl
private theorem rightSweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (2*n) ⟨0,[true]++L,rep P n++R⟩ = some ⟨0,[true]++rep P n++L,R⟩ := by
  simpa only [List.nil_append] using sweepR (table v) 0 [true] [] P P 2 (packetR v) n L R

def off (v : Bool) : Nat := if v then 1 else 0
private theorem back (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (2+2*(n+1-off v)) ⟨4,tail v,rep P (n+1)++R⟩ =
      some ⟨0,[true]++rep P (n+1)++tail v,R⟩ := by
  cases v with
  | false =>
    have h1 : run0 (table false) 2 ⟨4,tail false,rep P (n+1)++R⟩ =
        some ⟨0,[true]++tail false,rep P (n+1)++R⟩ := by rfl
    have H := join0 h1 (rightSweep false (n+1) (tail false) R)
    simpa only [off,Bool.false_eq_true,ite_false,Nat.sub_zero] using H
  | true =>
    have h1 : run0 (table true) 2 ⟨4,tail true,rep P (n+1)++R⟩ =
        some ⟨0,[true]++P++tail true,rep P n++R⟩ := by rfl
    have H := join0 h1 (rightSweep true n (P++tail true) R)
    have h : [true]++rep P n++(P++tail true)=[true]++rep P (n+1)++tail true := by
      calc
        _ = [true]++((rep P n++P)++tail true) := by simp only [List.append_assoc]
        _ = _ := by rw [rep_snoc];rfl
    rw [h] at H
    simpa only [off,ite_true,Nat.add_sub_cancel] using H
private theorem oneEnter (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 3 (A v n ([true]++R)) = some ⟨4,rep P (n+1)++tail v,[true,false]++R⟩ := by rfl
private theorem oneFinish (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 2 ⟨0,[true]++rep P (n+1)++tail v,[true,false]++R⟩ = some (A v (n+1) R) := by cases v <;> rfl

def oneCost (v : Bool) (n : Nat) : Nat := 3+2*(n+1)+(2+2*(n+1-off v))+2
private theorem one (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (oneCost v n) (A v n ([true]++R)) = some (A v (n+1) R) := by
  exact join0 (join0 (join0 (oneEnter v n R) (leftSweep v (n+1) (tail v) ([true,false]++R))) (back v n ([true,false]++R))) (oneFinish v n R)

def manyCost (v : Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => oneCost v n+manyCost v (n+1) k
private theorem many (v : Bool) (k n : Nat) (R : List Bool) :
    run0 (table v) (manyCost v n k) (A v n (rep [true] k++R)) = some (A v (n+k) R) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h1 := one v n (rep [true] k++R)
    have h2 := ih (n+1)
    have h := join0 h1 h2
    have e : n+1+k=n+(k+1) := by omega
    simpa only [manyCost,rep,List.append_assoc,e] using h
private theorem outerEnter (v : Bool) (n : Nat) :
    run0 (table v) 5 (B v n) = some ⟨4,[true]++rep P (n+1)++tail v,[true,false,true]⟩ := by rfl
private theorem outerTurn (v : Bool) (n : Nat) :
    run0 (table v) (if v then 7 else 9) ⟨4,[true]++tail v,rep P (n+1)++[true,false,true]⟩ =
      some (A v 0 (rep P (n+1)++[false,true])) := by
  have h : run0 (table v) (if v then 7 else 9) ⟨4,[true]++tail v,P++(rep P n++[true,false,true])⟩ =
      some (A v 0 ([true]++(rep P n++[true,false,true]))) := by cases v <;> rfl
  have e : [true]++(rep P n++[true,false,true])=rep P (n+1)++[false,true] := by
    calc
      _ = ([true]++rep P n)++[true,false,true] := by simp only [List.append_assoc]
      _ = (rep P n++P)++[false,true] := by rw [commute,List.append_assoc,List.append_assoc];rfl
      _ = _ := by rw [rep_snoc];rfl
  rw [e] at h
  simpa only [rep,List.append_assoc] using h

def outerCost (v : Bool) (n : Nat) : Nat := 5+2*(n+1)+(if v then 7 else 9)
private theorem outer (v : Bool) (n : Nat) :
    run0 (table v) (outerCost v n) (B v n) = some (A v 0 (rep [true] (2*(n+1))++[false,true])) := by
  have h1 := outerEnter v n
  rw [commute,List.append_assoc] at h1
  have h2 := leftSweep v (n+1) ([true]++tail v) [true,false,true]
  have h3 := outerTurn v n
  have H := join0 (join0 h1 h2) h3
  simpa only [outerCost,pairs] using H
private theorem finalEnter (v : Bool) (n : Nat) :
    run0 (table v) 3 (A v n [false,true]) = some ⟨4,rep P (n+2)++tail v,[true]⟩ := by rfl
private theorem finalTurn (v : Bool) (n : Nat) :
    run0 (table v) 5 ⟨0,[true]++rep P (n+2)++tail v,[true]⟩ = some (B v (n+2)) := by cases v <;> rfl

def finalCost (v : Bool) (n : Nat) : Nat := 3+2*(n+2)+(2+2*(n+2-off v))+5
private theorem final (v : Bool) (n : Nat) :
    run0 (table v) (finalCost v n) (A v n [false,true]) = some (B v (n+2)) := by
  exact join0 (join0 (join0 (finalEnter v n) (leftSweep v (n+2) (tail v) [true])) (back v (n+1) [true])) (finalTurn v n)

def epoch (v : Bool) (n : Nat) : Nat := outerCost v n+manyCost v 0 (2*(n+1))+finalCost v (2*(n+1))
private theorem advance (v : Bool) (n : Nat) :
    run0 (table v) (epoch v n) (B v n) = some (B v (2*n+4)) := by
  have h1 := outer v n
  have h2 := many v (2*(n+1)) 0 [false,true]
  simp only [Nat.zero_add] at h2
  have h3 := final v (2*(n+1))
  have H := join0 (join0 h1 h2) h3
  have e : 2*(n+1)+2=2*n+4 := by omega
  simpa only [epoch,e] using H

def width : Nat → Nat
  | 0 => 2
  | n+1 => 2*width n+4
def phase (v : Bool) (n : Nat) : Z0 := B v (width n)
theorem growth (v : Bool) (n : Nat) : run0 (table v) (epoch v (width n)) (phase v n) = some (phase v (n+1)) := by
  exact advance v (width n)
theorem entryA : run0 (table false) 35 ⟨0,[],[]⟩ = some (phase false 0) := by rfl
theorem entryB : run0 (table true) 31 ⟨0,[],[]⟩ = some (phase true 0) := by rfl
private theorem positive (v : Bool) (n : Nat) : 0<epoch v n := by simp only [epoch,outerCost];omega
theorem neverA (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never_of_growth _ (phase false) 35 (fun n=>epoch false (width n)) entryA (fun n=>positive false (width n)) (growth false) m hm
theorem neverB (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never_of_growth _ (phase true) 31 (fun n=>epoch true (width n)) entryB (fun n=>positive true (width n)) (growth true) m hm
#print axioms many
#print axioms growth
#print axioms neverA
#print axioms neverB
end BB6.Agent24Raw45D2LCLDoubling
