import Raw45PadZipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A0LCPair
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent24Raw45Pad

/-- Fifteen one-hole tables, including the four-move defect packet. -/
inductive V where | defect | lb0 | ra0 | rb0 | rc0 | la1z | lb1z | rd1z | rd0 | re0 | la1 | lb1 | lc1 | rb1 | rc1

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,false,2⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some (match v with
    | .defect => ⟨false,false,4⟩
    | .lb0 => ⟨true,false,4⟩
    | .ra0 => ⟨true,false,4⟩
    | .rb0 => ⟨true,false,4⟩
    | .rc0 => ⟨true,false,4⟩
    | .la1z => ⟨true,false,4⟩
    | .lb1z => ⟨true,false,4⟩
    | .rd1z => ⟨true,false,4⟩
    | .rd0 => ⟨true,false,4⟩
    | .re0 => ⟨true,false,4⟩
    | .la1 => ⟨true,false,4⟩
    | .lb1 => ⟨true,false,4⟩
    | .lc1 => ⟨true,false,4⟩
    | .rb1 => ⟨true,false,4⟩
    | .rc1 => ⟨true,false,4⟩))
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some (match v with
    | .defect => ⟨true,false,5⟩
    | .lb0 => ⟨false,false,5⟩
    | .ra0 => ⟨false,false,5⟩
    | .rb0 => ⟨false,false,5⟩
    | .rc0 => ⟨false,false,5⟩
    | .la1z => ⟨false,false,5⟩
    | .lb1z => ⟨false,false,5⟩
    | .rd1z => ⟨false,false,5⟩
    | .rd0 => ⟨true,false,5⟩
    | .re0 => ⟨true,false,5⟩
    | .la1 => ⟨true,false,5⟩
    | .lb1 => ⟨true,false,5⟩
    | .lc1 => ⟨true,false,5⟩
    | .rb1 => ⟨true,false,5⟩
    | .rc1 => ⟨true,false,5⟩))
  | (4,true) => some (some (match v with
    | .defect => ⟨false,true,4⟩
    | .lb0 => ⟨true,false,2⟩
    | .ra0 => ⟨true,false,2⟩
    | .rb0 => ⟨true,false,2⟩
    | .rc0 => ⟨true,false,2⟩
    | .la1z => ⟨true,false,2⟩
    | .lb1z => ⟨true,false,2⟩
    | .rd1z => ⟨true,false,2⟩
    | .rd0 => ⟨true,false,2⟩
    | .re0 => ⟨true,false,2⟩
    | .la1 => ⟨true,false,2⟩
    | .lb1 => ⟨true,false,2⟩
    | .lc1 => ⟨true,false,2⟩
    | .rb1 => ⟨true,false,2⟩
    | .rc1 => ⟨true,false,2⟩))
  | (5,false) => some (some (match v with
    | .defect => ⟨true,false,2⟩
    | .lb0 => ⟨false,false,1⟩
    | .ra0 => ⟨false,true,0⟩
    | .rb0 => ⟨false,true,1⟩
    | .rc0 => ⟨false,true,2⟩
    | .la1z => ⟨true,false,0⟩
    | .lb1z => ⟨true,false,1⟩
    | .rd1z => ⟨true,true,3⟩
    | .rd0 => ⟨false,true,3⟩
    | .re0 => ⟨false,true,4⟩
    | .la1 => ⟨true,false,0⟩
    | .lb1 => ⟨true,false,1⟩
    | .lc1 => ⟨true,false,2⟩
    | .rb1 => ⟨true,true,1⟩
    | .rc1 => ⟨true,true,2⟩))
  | (5,true) => none
  | _ => none

def I : List Bool := [true,true]
def O : List Bool := [false,true]
def A (n : Nat) (R : List Bool) : Z0 :=
  ⟨0,R.headD false::rep I (n+1),R.tail⟩
def PE (n : Nat) : Z0 := ⟨0,rep I (n+2),[]⟩

def sweepCost : V → Nat | .defect => 4 | _ => 2
def resetCost (v : V) (n : Nat) : Nat := 1+sweepCost v*(n+1)+3
def boundaryCost : V → Nat
  | .defect => 6
  | .lb0 => 9
  | .ra0 => 5
  | .rb0 => 9
  | .rc0 => 6
  | .la1z => 5
  | .lb1z => 9
  | .rd1z => 6
  | .rd0 => 5
  | .re0 => 7
  | .la1 => 5
  | .lb1 => 9
  | .lc1 => 6
  | .rb1 => 4
  | .rc1 => 8
def digitPrefix : V → List Bool
  | .defect => [false,true,true]
  | .lb0 => [true,true,true,true]
  | .ra0 => [true,true]
  | .rb0 => [true,true]
  | .rc0 => [true]
  | .la1z => [false,true,true,true]
  | .lb1z => [false,true,true,true]
  | .rd1z => [true,true,true]
  | .rd0 => [true,true]
  | .re0 => [true,true]
  | .la1 => [true,true,true,true]
  | .lb1 => [true,true,true,true]
  | .lc1 => [true,true,true]
  | .rb1 => [true,true,true]
  | .rc1 => [true,true,true]
def padding : V → List Bool
  | .defect => [false]
  | .lb0 => []
  | .ra0 => [false]
  | .rb0 => [false]
  | .rc0 => [false,false]
  | .la1z => []
  | .lb1z => [false]
  | .rd1z => []
  | .rd0 => [false]
  | .re0 => [false]
  | .la1 => []
  | .lb1 => [false]
  | .lc1 => [false]
  | .rb1 => []
  | .rc1 => [false]

private theorem padEq (v : V) : SideEq [] (padding v) := by
  cases v <;> first | exact sideRefl [] | exact zeroEq | exact padFalseTwice []

private theorem A_congr (n : Nat) {R S : List Bool} (h : SideEq R S) :
    Same (A n R) (A n S) :=
  ⟨rfl,sideCons (sideHead h) (sideRefl _),sideTail h⟩

private theorem rot (n : Nat) : [true]++rep I n = rep I n++[true] := by
  simpa only [I,List.cons_append,List.nil_append] using rotate true [true] n

private theorem put0 (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) 2 (A n (O++R)) (A (n+1) R) := by
  apply exactReach
  cases v <;> rfl

private theorem packet (v : V) (L R : List Bool) :
    run0 (table v) (sweepCost v) ⟨2,I++L,R⟩ = some ⟨2,L,I++R⟩ := by
  cases v <;> rfl

private theorem enterReset (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) 1 (A n (true::R)) = some ⟨2,rep I (n+1),false::R⟩ := by
  cases v <;> rfl

private theorem turnRaw (v : V) (R : List Bool) :
    run0 (table v) 3 ⟨2,[],I++R⟩ =
      some ⟨0,(A 0 R).l++[false],(A 0 R).r⟩ := by
  cases v <;> rfl

private theorem turn (v : V) (R : List Bool) :
    Reach (table v) 3 ⟨2,[],I++R⟩ (A 0 R) :=
  outCongr (exactReach (turnRaw v R))
    ⟨rfl,sideSymm (padFalse (A 0 R).l),sideRefl _⟩

private theorem resetSingle (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) (resetCost v n) (A n (true::R)) (A 0 (rep I n++false::R)) := by
  have h1 := exactReach (enterReset v n R)
  have h2 : Reach (table v) (sweepCost v*(n+1))
      ⟨2,rep I (n+1),false::R⟩ ⟨2,[],I++(rep I n++false::R)⟩ := by
    apply exactReach
    simpa only [List.nil_append,List.append_nil,rep,List.append_assoc] using
      sweepL (table v) 2 [] [] I I (sweepCost v) (packet v) (n+1) [] (false::R)
  exact joinR (joinR h1 h2) (turn v (rep I n++false::R))

private theorem reset (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) (resetCost v n) (A n (I++R)) (A 0 (rep I n++O++R)) := by
  simpa only [I,O,List.cons_append,List.nil_append,List.append_assoc] using
    resetSingle v n (true::R)

def countCost (v : V) (n : Nat) := BB6.Agent24Raw45Pad.cost (resetCost v) 2 n
def zeroCost (v : V) (n : Nat) := skipCost (resetCost v) 2 n
private theorem count (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) (countCost v n) (A 0 (rep I n++R)) (A n R) :=
  counter (table v) A I O (resetCost v) 2 (reset v) (put0 v) n R
private theorem countZero (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) (zeroCost v n) (A 0 (O++(rep I n++R))) (A (n+1) R) :=
  counterZero (table v) A I O (resetCost v) 2 (reset v) (put0 v) n R

private theorem overflowRaw (v : V) (n : Nat) :
    run0 (table v) 7 (A n [false]) = some (PE (n+1)) := by
  cases v <;> rfl

private theorem overflow (v : V) (n : Nat) :
    Reach (table v) 7 (A n [false]) (PE (n+1)) :=
  exactReach (overflowRaw v n)

private theorem finishEven (v : V) (n : Nat) :
    Reach (table v) (countCost v n+7) (A 0 (rep I n++[false])) (PE (n+1)) :=
  joinR (count v n [false]) (overflow v n)

private theorem afterOdd (v : V) (n : Nat) :
    Reach (table v) (resetCost v n+(countCost v n+7))
      (A n [true,false]) (PE (n+1)) := by
  have h := resetSingle v n [false]
  have h' : Reach (table v) (resetCost v n) (A n [true,false])
      (A 0 (rep I n++[false])) := by
    apply outCongr h
    apply A_congr
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      sideSymm (padFalse (rep I n++[false]))
  exact joinR h' (finishEven v n)

private theorem finishOdd (v : V) (n : Nat) :
    Reach (table v) (countCost v n+(resetCost v n+(countCost v n+7)))
      (A 0 (rep I n++[true,false])) (PE (n+1)) :=
  joinR (count v n [true,false]) (afterOdd v n)

private theorem finishZeroEven (v : V) (n : Nat) :
    Reach (table v) (zeroCost v n+7) (A 0 (O++(rep I n++[false]))) (PE (n+2)) :=
  joinR (countZero v n [false]) (overflow v (n+1))

private theorem finishZeroOdd (v : V) (n : Nat) :
    Reach (table v) (zeroCost v n+(resetCost v (n+1)+(countCost v (n+1)+7)))
      (A 0 (O++(rep I n++[true,false]))) (PE (n+2)) :=
  joinR (countZero v n [true,false]) (afterOdd v (n+1))

private theorem boundaryRaw (v : V) (R : List Bool) :
    run0 (table v) (boundaryCost v) ⟨2,[true],I++R⟩ =
      some ⟨0,(A 0 (digitPrefix v++R)).l++padding v,(A 0 (digitPrefix v++R)).r⟩ := by
  cases v <;> rfl

private theorem boundary (v : V) (R : List Bool) :
    Reach (table v) (boundaryCost v) ⟨2,[true],I++R⟩ (A 0 (digitPrefix v++R)) := by
  apply outCongr (exactReach (boundaryRaw v R))
  refine ⟨rfl,?_,sideRefl _⟩
  apply sideSymm
  simpa only [List.append_nil] using sideAppend (A 0 (digitPrefix v++R)).l (padEq v)

def entranceCost (v : V) (n : Nat) := 1+sweepCost v*(n+1)+boundaryCost v
private theorem entrance (v : V) (n : Nat) :
    Reach (table v) (entranceCost v n) (PE n) (A 0 (digitPrefix v++(rep I n++[false]))) := by
  have h1 : Reach (table v) 1 (PE n) ⟨2,rep I (n+1)++[true],[false]⟩ := by
    apply exactReach
    rw [← rot]
    cases v <;> rfl
  have h2 : Reach (table v) (sweepCost v*(n+1))
      ⟨2,rep I (n+1)++[true],[false]⟩ ⟨2,[true],I++(rep I n++[false])⟩ := by
    apply exactReach
    simpa only [List.nil_append,rep,List.append_assoc] using
      sweepL (table v) 2 [] [] I I (sweepCost v) (packet v) (n+1) [true] [false]
  exact joinR (joinR h1 h2) (boundary v (rep I n++[false]))

private theorem oddWord (n : Nat) :
    [true]++(rep I n++[false]) = rep I n++[true,false] := by
  rw [← List.append_assoc,rot,List.append_assoc]
  rfl

private theorem oddOneWord (n : Nat) :
    [true,true,true]++(rep I n++[false]) = rep I (n+1)++[true,false] := by
  change I++([true]++(rep I n++[false])) = _
  rw [oddWord]
  simp only [rep,List.append_assoc]

private theorem zeroOddWord (n : Nat) :
    [false,true,true]++(rep I n++[false]) = O++(rep I n++[true,false]) := by
  change O++([true]++(rep I n++[false])) = _
  rw [oddWord]

def suffixCost (v : V) (n : Nat) : Nat := match v with
  | .defect => zeroCost .defect n+(resetCost .defect (n+1)+(countCost .defect (n+1)+7))
  | .lb0 => countCost .lb0 (n+2)+7
  | .ra0 => countCost .ra0 (n+1)+7
  | .rb0 => countCost .rb0 (n+1)+7
  | .rc0 => countCost .rc0 n+(resetCost .rc0 n+(countCost .rc0 n+7))
  | .la1z => zeroCost .la1z (n+1)+7
  | .lb1z => zeroCost .lb1z (n+1)+7
  | .rd1z => countCost .rd1z (n+1)+(resetCost .rd1z (n+1)+(countCost .rd1z (n+1)+7))
  | .rd0 => countCost .rd0 (n+1)+7
  | .re0 => countCost .re0 (n+1)+7
  | .la1 => countCost .la1 (n+2)+7
  | .lb1 => countCost .lb1 (n+2)+7
  | .lc1 => countCost .lc1 (n+1)+(resetCost .lc1 (n+1)+(countCost .lc1 (n+1)+7))
  | .rb1 => countCost .rb1 (n+1)+(resetCost .rb1 (n+1)+(countCost .rb1 (n+1)+7))
  | .rc1 => countCost .rc1 (n+1)+(resetCost .rc1 (n+1)+(countCost .rc1 (n+1)+7))
def delta : V → Nat
  | .defect => 2
  | .lb0 => 3
  | .ra0 => 2
  | .rb0 => 2
  | .rc0 => 1
  | .la1z => 3
  | .lb1z => 3
  | .rd1z => 2
  | .rd0 => 2
  | .re0 => 2
  | .la1 => 3
  | .lb1 => 3
  | .lc1 => 2
  | .rb1 => 2
  | .rc1 => 2

private theorem finish (v : V) (n : Nat) :
    Reach (table v) (suffixCost v n) (A 0 (digitPrefix v++(rep I n++[false]))) (PE (n+delta v)) := by
  cases v with
  | defect =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishZeroOdd .defect n
  | lb0 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishEven .lb0 (n+2)
  | ra0 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishEven .ra0 (n+1)
  | rb0 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishEven .rb0 (n+1)
  | rc0 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishOdd .rc0 n
  | la1z =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishZeroEven .la1z (n+1)
  | lb1z =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishZeroEven .lb1z (n+1)
  | rd1z =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishOdd .rd1z (n+1)
  | rd0 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishEven .rd0 (n+1)
  | re0 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishEven .re0 (n+1)
  | la1 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishEven .la1 (n+2)
  | lb1 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishEven .lb1 (n+2)
  | lc1 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishOdd .lc1 (n+1)
  | rb1 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishOdd .rb1 (n+1)
  | rc1 =>
    simpa only [suffixCost,delta,digitPrefix,oddWord,oddOneWord,zeroOddWord,rep,I,O,List.cons_append,List.nil_append,List.append_assoc] using finishOdd .rc1 (n+1)

def epoch (v : V) (n : Nat) := entranceCost v n+suffixCost v n

theorem entry (v : V) : Reach (table v) 7 ⟨0,[],[]⟩ (PE 0) := by
  apply exactReach
  cases v <;> rfl

theorem growth (v : V) (n : Nat) :
    Reach (table v) (epoch v n) (PE n) (PE (n+delta v)) :=
  joinR (entrance v n) (finish v n)

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  BB6.Agent24Raw45Pad.never_of_growth (table v) (fun n => PE (delta v*n)) 7
    (fun n => epoch v (delta v*n)) (by simpa using entry v)
    (fun n => by simp only [epoch,entranceCost]; omega)
    (fun n => by simpa only [Nat.mul_succ] using growth v (delta v*n)) m hm

#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A0LCPair
