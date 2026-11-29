import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2LCRECounterBC
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper

def table (v : Bool) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,false,5⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,2⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,true,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,true,0⟩)
  | (5,false) => some (some ⟨false,true,if v then 3 else 0⟩)
  | (5,true) => some (some ⟨true,false,5⟩)
  | _ => none

def Z : List Bool := [true,true]
def I : List Bool := [true,false]
def A (n : Nat) (R : List Bool) : Z0 := ⟨0,[false]++rep Z n++[false],R⟩
def B (n : Nat) (R : List Bool) : Z0 := ⟨0,[true,true,true]++rep Z n++[false],R⟩
private theorem put1 (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 4 (A n (I++R)) = some (A (n+1) R) := by rfl
private theorem put0 (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 4 (A n (Z++R)) = some (B n R) := by rfl
private theorem packet (v : Bool) (L R : List Bool) :
    run0 (table v) 2 ⟨5,Z++L,R⟩ = some ⟨5,L,Z++R⟩ := by rfl
private theorem sweep (v : Bool) (n : Nat) (L R : List Bool) :
    run0 (table v) (2*n) ⟨5,rep Z n++L,R⟩ = some ⟨5,L,rep Z n++R⟩ := by
  simpa only [List.nil_append] using sweepL (table v) 5 [] [] Z Z 2 (packet v) n L R
private theorem commute (n : Nat) : [true]++rep Z n = rep Z n++[true] := by
  simpa only [Z,List.cons_append,List.nil_append] using rotate true [true] n
private theorem enter (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) 1 (B n R) = some ⟨5,rep Z (n+1)++[false],[false]++R⟩ := by rfl
private theorem turnA (R : List Bool) :
    run0 (table false) 3 ⟨5,[false],[true]++R⟩ = some (A 0 R) := by rfl
private theorem resetA (n : Nat) (R : List Bool) :
    run0 (table false) (2*n+6) (B n R) = some (A 0 (rep Z n++I++R)) := by
  have h1 := enter false n R
  have h2 := sweep false (n+1) [false] ([false]++R)
  have h3 : run0 (table false) 3 ⟨5,[false],rep Z (n+1)++([false]++R)⟩ =
      some (A 0 (rep Z n++I++R)) := by
    rw [show rep Z (n+1)++([false]++R) = [true]++(rep Z n++[true,false]++R) by
      change [true,true]++(rep Z n++([false]++R)) = _
      change [true]++([true]++(rep Z n++([false]++R))) = _
      rw [← List.append_assoc [true] (rep Z n),commute n,List.append_assoc,List.append_assoc];rfl]
    exact turnA _
  have H := join0 (join0 h1 h2) h3
  have e : 1+2*(n+1)+3=2*n+6 := by omega
  simpa only [e] using H
private theorem turnD1 (R : List Bool) :
    run0 (table true) 5 ⟨5,[false],[true,true,true]++R⟩ = some (B 0 R) := by rfl
private theorem resetD0 (R : List Bool) :
    run0 (table true) 8 (B 0 R) = some (A 1 R) := by rfl
private theorem resetD (n : Nat) (R : List Bool) :
    run0 (table true) (2*n+18) (B (n+1) R) = some (A 1 (rep Z n++I++R)) := by
  have h1 := enter true (n+1) R
  have h2 := sweep true (n+2) [false] ([false]++R)
  have h3 : run0 (table true) 5 ⟨5,[false],rep Z (n+2)++([false]++R)⟩ = some (B 0 (rep Z n++I++R)) := by
    have e : rep Z (n+2)++([false]++R) = [true,true,true]++(rep Z n++I++R) := by
      change [true,true,true,true]++(rep Z n++([false]++R)) = _
      have h := commute n
      simp only [I,List.append_assoc] at h ⊢
      change [true,true,true]++([true]++(rep Z n++([false]++R))) = _
      rw [← List.append_assoc [true] (rep Z n),h,List.append_assoc];rfl
    rw [e];exact turnD1 _
  have h4 := resetD0 (rep Z n++I++R)
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have e : 1+2*(n+2)+5+8=2*n+18 := by omega
  simpa only [e] using H

def base (v : Bool) : Nat := if v then 1 else 0
def resetCost (v : Bool) (n : Nat) : Nat := 2*n+(if v then 22 else 10)
private theorem reset (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A (n+base v) (Z++R)) = some (A (base v) (rep Z n++I++R)) := by
  cases v with
  | false =>
    have H := join0 (put0 false n R) (resetA n R)
    have e : 4+(2*n+6)=resetCost false n := by simp [resetCost];omega
    simpa only [e,base,Bool.false_eq_true,ite_false,Nat.add_zero] using H
  | true =>
    have H := join0 (put0 true (n+1) R) (resetD n R)
    have e : 4+(2*n+18)=resetCost true n := by simp [resetCost];omega
    simpa only [e,base,ite_true] using H

def counterCost (v : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2*counterCost v n+resetCost v n+4
private theorem counter (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) (counterCost v n) (A (base v) (rep Z n++R)) = some (A (n+base v) R) := by
  induction n generalizing R with
  | zero => simp [counterCost,run0,rep]
  | succ n ih =>
    have h1 := ih (Z++R)
    have e : rep Z (n+1)++R = rep Z n++(Z++R) := by rw [← List.append_assoc,rep_snoc];rfl
    rw [← e] at h1
    have h2 := reset v n R
    have h3 : run0 (table v) (counterCost v n) (A (base v) (rep Z n++I++R)) = some (A (n+base v) (I++R)) := by
      simpa only [List.append_assoc] using ih (I++R)
    have h4 := put1 v (n+base v) R
    have H := join0 (join0 (join0 h1 h2) h3) h4
    have t : counterCost v n+resetCost v n+counterCost v n+4=counterCost v (n+1) := by simp only [counterCost];omega
    have e' : n+base v+1=n+1+base v := by omega
    simpa only [t,e'] using H

def phase (n : Nat) : Z0 := ⟨0,rep Z (n+3)++[false],[]⟩
private theorem outerEnter (v : Bool) (n : Nat) :
    run0 (table v) 1 (phase n) = some ⟨5,[true]++rep Z (n+2)++[false],[false]⟩ := by rfl
private theorem outerSweep (v : Bool) (n : Nat) :
    run0 (table v) (2*n+5) ⟨5,[true]++rep Z (n+2)++[false],[false]⟩ =
      some ⟨5,[false],[true]++rep Z (n+2)++[false]⟩ := by
  have h1 : run0 (table v) 1 ⟨5,[true]++rep Z (n+2)++[false],[false]⟩ =
      some ⟨5,rep Z (n+2)++[false],[true,false]⟩ := by rfl
  have h2 := sweep v (n+2) [false] [true,false]
  have H := join0 h1 h2
  have e : 1+2*(n+2)=2*n+5 := by omega
  rw [e] at H
  have e' : rep Z (n+2)++[true,false] = [true]++rep Z (n+2)++[false] := by
    rw [show [true,false]=[true]++[false] by rfl,←List.append_assoc,←commute]
  rw [e'] at H
  exact H
private theorem outerA (n : Nat) :
    run0 (table false) (2*n+9) (phase n) = some (A 0 (rep Z (n+2)++[false])) := by
  have h1 := outerEnter false n
  have h2 := outerSweep false n
  have h3 : run0 (table false) 3 ⟨5,[false],[true]++rep Z (n+2)++[false]⟩ =
      some (A 0 (rep Z (n+2)++[false])) := by rfl
  have H := join0 (join0 h1 h2) h3
  have e : 1+(2*n+5)+3=2*n+9 := by omega
  simpa only [e] using H
private theorem outerD (n : Nat) :
    run0 (table true) (2*n+19) (phase n) = some (A 1 (rep Z (n+1)++[false])) := by
  have h1 := outerEnter true n
  have h2 := outerSweep true n
  have h3 : run0 (table true) 5 ⟨5,[false],[true]++rep Z (n+2)++[false]⟩ = some (B 0 (rep Z (n+1)++[false])) := by rfl
  have h4 := resetD0 (rep Z (n+1)++[false])
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have e : 1+(2*n+5)+5+8=2*n+19 := by omega
  simpa only [e] using H
private theorem finish (v : Bool) (n : Nat) :
    run0 (table v) 9 (A (n+2) [false]) = some (phase (n+1)) := by rfl

def cost (v : Bool) (n : Nat) : Nat := 2*n+(if v then 28 else 18)+counterCost v (n+2-base v)
theorem growth (v : Bool) (n : Nat) : run0 (table v) (cost v n) (phase n) = some (phase (n+1)) := by
  cases v with
  | false =>
    have H := join0 (join0 (outerA n) (counter false (n+2) [false])) (finish false n)
    have e : (2*n+9)+counterCost false (n+2)+9=cost false n := by simp [cost,base];omega
    simpa only [e,base,Bool.false_eq_true,ite_false,Nat.add_zero] using H
  | true =>
    have H := join0 (join0 (outerD n) (counter true (n+1) [false])) (finish true n)
    have e : (2*n+19)+counterCost true (n+1)+9=cost true n := by
      have h : n+2-base true=n+1 := by simp [base]
      simp only [cost,ite_true,h];omega
    simpa only [e,base,ite_true] using H

theorem entryA : run0 (table false) 39 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem entryD : run0 (table true) 35 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem neverA (m : Machine) (hm : compatible (table false) m) : NeverHalts m :=
  never_of_growth _ phase 39 (cost false) entryA (fun n => by simp [cost];omega) (growth false) m hm
theorem neverD (m : Machine) (hm : compatible (table true) m) : NeverHalts m :=
  never_of_growth _ phase 35 (cost true) entryD (fun n => by simp [cost];omega) (growth true) m hm
#print axioms counter
#print axioms growth
#print axioms neverA
#print axioms neverD
end BB6.Agent24Raw45D2LCRECounterBC
