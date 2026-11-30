import Raw45PadZipper
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A0LCSweep
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent24Raw45Pad

inductive V where | eSweep | fBase1 | fSweep

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,false,2⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => match v with
    | .eSweep => some (some ⟨true,false,4⟩)
    | .fBase1 => some (some ⟨true,true,4⟩)
    | .fSweep => some (some ⟨true,true,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨false,false,5⟩)
  | (4,true) => match v with
    | .eSweep => some (some ⟨true,false,4⟩)
    | .fBase1 => none
    | .fSweep => none
  | (5,false) => match v with
    | .eSweep => some (some ⟨false,true,2⟩)
    | .fBase1 => some (some ⟨false,true,1⟩)
    | .fSweep => some (some ⟨false,true,3⟩)
  | (5,true) => match v with
    | .eSweep => none
    | .fBase1 => some (some ⟨true,false,5⟩)
    | .fSweep => some (some ⟨true,false,5⟩)
  | _ => none

def I : List Bool := [true,true]
def O : List Bool := [false,true]
def U (n : Nat) := rep [true] n
def base : V → Nat | .fBase1 => 1 | _ => 2
def B (v : V) := U (base v)
def A (v : V) (n : Nat) (R : List Bool) : Z0 :=
  ⟨0,R.headD false::(rep I n++B v),R.tail⟩
def PE (n : Nat) : Z0 := ⟨0,rep I (n+2),[]⟩
def PO (n : Nat) : Z0 := ⟨0,true::rep I (n+3),[]⟩

private theorem uadd (a b : Nat) : U (a+b) = U a++U b := by
  induction a with
  | zero => simp [U,rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega]
    simpa only [U,rep,List.cons_append,List.nil_append] using congrArg (List.cons true) ih

private theorem pairs (n : Nat) : rep I n = U (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change true::true::rep I n = true::true::U (2*n)
    rw [ih]

private theorem ufront (n : Nat) : true::U n = U n++[true] := by
  have h := uadd n 1
  exact h

private theorem A_congr (v : V) (n : Nat) {R S : List Bool} (h : SideEq R S) :
    Same (A v n R) (A v n S) :=
  ⟨rfl,sideCons (sideHead h) (sideRefl _),sideTail h⟩

private theorem put0 (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) 2 (A v n (O++R)) (A v (n+1) R) := by
  apply exactReach
  cases v <;> rfl

def state : V → Fin 6 | .eSweep => 4 | _ => 5
def turnCost : V → Nat | .eSweep => 5 | .fBase1 => 2 | .fSweep => 3
def pad : V → List Bool | .eSweep => [false,false] | _ => [false]

private theorem packet (v : V) (L R : List Bool) :
    run0 (table v) 1 ⟨state v,true::L,R⟩ = some ⟨state v,L,true::R⟩ := by
  cases v <;> rfl

private theorem sweep (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) n ⟨state v,U n,R⟩ ⟨state v,[],U n++R⟩ := by
  apply exactReach
  simpa only [U,Nat.one_mul,List.nil_append,List.append_nil] using
    sweepL (table v) (state v) [] [] [true] [true] 1 (packet v) n [] R

private theorem turnRaw (v : V) (R : List Bool) :
    run0 (table v) (turnCost v) ⟨state v,[],B v++R⟩ =
      some ⟨0,(A v 0 R).l++pad v,(A v 0 R).r⟩ := by
  cases v <;> rfl

private theorem turn (v : V) (R : List Bool) :
    Reach (table v) (turnCost v) ⟨state v,[],B v++R⟩ (A v 0 R) := by
  apply outCongr (exactReach (turnRaw v R))
  refine ⟨rfl,?_,sideRefl _⟩
  cases v with
  | eSweep => exact sideSymm (padFalseTwice _)
  | fBase1 => exact sideSymm (padFalse _)
  | fSweep => exact sideSymm (padFalse _)

/-- Arbitrary unary left width, not just even paired widths. -/
def drainCost (v : V) (n : Nat) : Nat :=
  match v with | .eSweep => 2+(n+1)+5 | .fBase1 => 3+(n+1)+2 | .fSweep => 3+(n+2)+3

private theorem drain (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) (drainCost v n) ⟨0,true::U (n+base v),R⟩
      (A v 0 (U n++false::R)) := by
  cases v with
  | eSweep =>
    have h1 : Reach (table .eSweep) 2 ⟨0,true::U (n+2),R⟩
        ⟨4,U (n+1),true::false::R⟩ := by
      apply exactReach
      rfl
    have h2 := sweep .eSweep (n+1) (true::false::R)
    have e : U (n+1)++true::false::R = B .eSweep++(U n++false::R) := by
      change true::(U n++true::false::R) = true::true::(U n++false::R)
      rw [show U n++true::false::R = true::(U n++false::R) by
        have h := congrArg (fun x => x++false::R) (ufront n)
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h.symm]
    rw [e] at h2
    exact joinR (joinR h1 h2) (turn .eSweep (U n++false::R))
  | fBase1 =>
    have h1 : Reach (table .fBase1) 3 ⟨0,true::U (n+1),R⟩
        ⟨5,U (n+1),false::R⟩ := by apply exactReach; rfl
    have h2 := sweep .fBase1 (n+1) (false::R)
    exact joinR (joinR h1 h2) (turn .fBase1 (U n++false::R))
  | fSweep =>
    have h1 : Reach (table .fSweep) 3 ⟨0,true::U (n+2),R⟩
        ⟨5,U (n+2),false::R⟩ := by apply exactReach; rfl
    have h2 := sweep .fSweep (n+2) (false::R)
    exact joinR (joinR h1 h2) (turn .fSweep (U n++false::R))

def resetCost (v : V) (n : Nat) := drainCost v (2*n)
private theorem resetSingle (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) (resetCost v n) (A v n (true::R))
      (A v 0 (rep I n++false::R)) := by
  simpa only [resetCost,A,List.headD_cons,List.tail_cons,B,pairs,← uadd] using drain v (2*n) R

private theorem reset (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) (resetCost v n) (A v n (I++R)) (A v 0 (rep I n++O++R)) := by
  simpa only [I,O,List.cons_append,List.nil_append,List.append_assoc] using resetSingle v n (true::R)

def countCost (v : V) (n : Nat) := BB6.Agent24Raw45Pad.cost (resetCost v) 2 n
private theorem count (v : V) (n : Nat) (R : List Bool) :
    Reach (table v) (countCost v n) (A v 0 (rep I n++R)) (A v n R) :=
  counter (table v) (A v) I O (resetCost v) 2 (reset v) (put0 v) n R

private theorem overflowRaw (v : V) (n : Nat) :
    run0 (table v) 7 (A v n [false]) =
      some ⟨0,rep I 2++(rep I n++B v),[]⟩ := by
  cases v <;> rfl

private theorem evenIn (v : V) (h : base v = 2) (n : Nat) :
    PE n = ⟨0,true::U (2*n+1+base v),[]⟩ := by
  rw [h,PE,pairs] <;> rfl

private theorem enterEven (v : V) (h : base v = 2) (n : Nat) :
    Reach (table v) (drainCost v (2*n+1)) (PE n)
      (A v 0 (rep I n++[true,false])) := by
  have e : U (2*n+1)++[false] = rep I n++[true,false] := by
    rw [uadd,← pairs]
    simp only [U,rep,List.cons_append,List.nil_append,List.append_assoc]
  rw [evenIn v h n]
  simpa only [e] using drain v (2*n+1) []

private theorem overflowEven (v : V) (h : base v = 2) (n : Nat) :
    Reach (table v) 7 (A v n [false]) (PE (n+1)) := by
  apply exactReach
  have e : B v = I := by rw [B,h];rfl
  have H := overflowRaw v n
  rw [e] at H
  simpa only [PE,rep,List.append_assoc,rep_snoc,List.nil_append] using H

private theorem afterOdd (v : V) (h : base v = 2) (n : Nat) :
    Reach (table v) (resetCost v n+(countCost v n+7))
      (A v n [true,false]) (PE (n+1)) := by
  have H := resetSingle v n [false]
  have H' : Reach (table v) (resetCost v n) (A v n [true,false]) (A v 0 (rep I n++[false])) := by
    apply outCongr H
    apply A_congr
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using sideSymm (padFalse (rep I n++[false]))
  exact joinR H' (joinR (count v n [false]) (overflowEven v h n))

def epoch2 (v : V) (n : Nat) :=
  drainCost v (2*n+1)+(countCost v n+(resetCost v n+(countCost v n+7)))
theorem growth2 (v : V) (h : base v = 2) (n : Nat) :
    Reach (table v) (epoch2 v n) (PE n) (PE (n+1)) :=
  joinR (enterEven v h n) (joinR (count v n [true,false]) (afterOdd v h n))

private theorem enterBaseEven (n : Nat) :
    Reach (table .fBase1) (drainCost .fBase1 (2*(n+1))) (PE n)
      (A .fBase1 0 (rep I (n+1)++[false])) := by
  have e : PE n = ⟨0,true::U (2*(n+1)+base .fBase1),[]⟩ := by
    rw [PE,pairs] <;> rfl
  rw [e]
  simpa only [← pairs] using drain .fBase1 (2*(n+1)) []

private theorem overflowBase (n : Nat) :
    Reach (table .fBase1) 7 (A .fBase1 (n+1) [false]) (PO n) := by
  apply exactReach
  have H := overflowRaw .fBase1 (n+1)
  have e : rep I 2++(rep I (n+1)++B .fBase1) = true::rep I (n+3) := by
    change rep I (n+3)++[true] = true::rep I (n+3)
    have hr : true::rep I (n+3) = rep I (n+3)++[true] := by
      simpa only [I,List.cons_append,List.nil_append] using rotate true [true] (n+3)
    exact hr.symm
  rw [e] at H
  exact H

private theorem enterBaseOdd (n : Nat) :
    Reach (table .fBase1) (drainCost .fBase1 (2*(n+2)+1)) (PO n)
      (A .fBase1 0 (rep I (n+2)++[true,false])) := by
  have e : PO n = ⟨0,true::U (2*(n+2)+1+base .fBase1),[]⟩ := by
    rw [PO,pairs] <;> rfl
  rw [e]
  have ew : U (2*(n+2)+1)++[false] = rep I (n+2)++[true,false] := by
    rw [uadd,← pairs]
    simp only [U,rep,List.cons_append,List.nil_append,List.append_assoc]
  simpa only [ew] using drain .fBase1 (2*(n+2)+1) []

private theorem finishBaseOdd (n : Nat) :
    Reach (table .fBase1) (countCost .fBase1 (n+2))
      (A .fBase1 0 (rep I (n+2)++[true,false])) (PE (n+1)) := by
  apply outCongr (count .fBase1 (n+2) [true,false])
  refine ⟨rfl,?_,?_⟩
  · have e : true::(rep I (n+2)++B .fBase1) = rep I (n+3) := by
      have hr : [true]++rep I (n+2) = rep I (n+2)++[true] := by
        simpa only [I,List.cons_append,List.nil_append] using rotate true [true] (n+2)
      change [true]++(rep I (n+2)++[true]) = _
      rw [← List.append_assoc,hr,List.append_assoc]
      change rep I (n+2) ++ I = rep I (n+3)
      rw [rep_snoc]
      rfl
    change SideEq (true::(rep I (n+2)++B .fBase1)) (rep I (n+3))
    rw [e]
    exact sideRefl _
  · exact sideSymm zeroEq

def epoch1 (n : Nat) :=
  (drainCost .fBase1 (2*(n+1))+(countCost .fBase1 (n+1)+7))+
  (drainCost .fBase1 (2*(n+2)+1)+countCost .fBase1 (n+2))
theorem growth1 (n : Nat) : Reach (table .fBase1) (epoch1 n) (PE n) (PE (n+1)) :=
  joinR (joinR (enterBaseEven n) (joinR (count .fBase1 (n+1) [false]) (overflowBase n)))
    (joinR (enterBaseOdd n) (finishBaseOdd n))

def epoch (v : V) (n : Nat) : Nat :=
  match v with | .fBase1 => epoch1 n | _ => epoch2 v n
theorem entry (v : V) : Reach (table v) 7 ⟨0,[],[]⟩ (PE 0) := by
  apply exactReach
  cases v <;> rfl
theorem growth (v : V) (n : Nat) : Reach (table v) (epoch v n) (PE n) (PE (n+1)) := by
  cases v with
  | eSweep => exact growth2 .eSweep rfl n
  | fSweep => exact growth2 .fSweep rfl n
  | fBase1 => exact growth1 n

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  BB6.Agent24Raw45Pad.never_of_growth (table v) PE 7 (epoch v) (entry v)
    (fun n => by cases v <;> simp only [epoch,epoch1,epoch2,drainCost] <;> omega)
    (growth v) m hm

#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A0LCSweep
