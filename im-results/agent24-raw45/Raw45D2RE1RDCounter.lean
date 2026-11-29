import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2RE1RDCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45CounterPump

/-- Six live one-hole residuals of B1=0RE, E1=1RD or 1RE. -/
inductive V where | rf | lc | rb | re | lcre | rbre

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,false,5⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,true,4⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true) => some (some (match v with
    | .lcre | .rbre => ⟨true,true,4⟩ | _ => ⟨true,true,3⟩))
  | (5,false) => some (some ⟨false,false,0⟩)
  | (5,true) => some (some (match v with
    | .rf => ⟨false,true,5⟩ | .lc | .lcre => ⟨true,false,2⟩
    | .rb | .rbre => ⟨true,true,1⟩ | .re => ⟨true,true,4⟩))
  | _ => none

def Z : List Bool := [false,false]
def I : List Bool := [true,false]
def P : List Bool := [false,true]
def shift : V → Nat | .re => 0 | _ => 2
def marker : V → List Bool | .lc | .lcre => [true,false] | _ => [true]
def preCost : V → Nat | .rf => 13 | .lc => 13 | .rb | .rbre => 11 | .re => 1 | .lcre => 15
def initial : V → Nat | .re => 2 | _ => 0
/-- E scans the next bit; the n carry bits and shift fixed low bits lie to its left. -/
def A (v : V) (n : Nat) (R : List Bool) : Z0 :=
  ⟨4,R.headD false :: (rep P (n+shift v)++marker v),R.tail⟩

private theorem rep_add' (W : List Bool) (a b : Nat) : rep W (a+b) = rep W a ++ rep W b := by
  induction a with
  | zero => simp [rep]
  | succ a ih =>
    rw [show a+1+b=a+b+1 by omega,rep,ih,rep,List.append_assoc]

/-- A completed carry resets the low prefix; the turn reestablishes the fixed frame. -/
private theorem prelude (v : V) (R : List Bool) :
    run0 (table v) (preCost v) ⟨5,marker v,rep Z (shift v)++R⟩ = some (A v 0 R) := by
  cases v <;> rfl

private theorem packet (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨5,P++L,R⟩ = some ⟨5,L,Z++R⟩ := by cases v <;> rfl

private theorem erase (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (2*(n+shift v)) ⟨5,rep P (n+shift v)++marker v,R⟩ =
      some ⟨5,marker v,rep Z (n+shift v)++R⟩ := by
  simpa only [List.nil_append] using
    sweepL (table v) 5 [] [] P Z 2 (packet v) (n+shift v) (marker v) R

def putCost : V → Nat | .lcre => 6 | _ => 4

private theorem put1 (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (putCost v) (A v n (I++R)) = some (A v (n+1) R) := by
  have h : run0 (table v) (putCost v) (A v n (I++R)) =
      some ⟨4,R.headD false :: false :: true :: (rep P (n+shift v)++marker v),R.tail⟩ := by
    cases v <;> rfl
  have e : n+1+shift v=n+shift v+1 := by omega
  simpa only [A,e,rep,P,List.append_assoc,List.cons_append,List.nil_append] using h

private theorem putTop (v : V) (n : Nat) :
    run0 (table v) (putCost v) (A v n [true]) = some (A v (n+1) []) := by
  have h : run0 (table v) (putCost v) (A v n [true]) =
      some ⟨4,false :: false :: true :: (rep P (n+shift v)++marker v),[]⟩ := by
    cases v <;> rfl
  have e : n+1+shift v=n+shift v+1 := by omega
  simpa only [A,e,rep,P,List.append_assoc,List.cons_append,List.nil_append,List.headD,List.tail] using h

def resetCost (v : V) (n : Nat) : Nat := 1+2*(n+shift v)+preCost v

private theorem reset (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A v n (Z++R)) = some (A v 0 (rep Z n++I++R)) := by
  have h1 : run0 (table v) 1 (A v n (Z++R)) =
      some ⟨5,rep P (n+shift v)++marker v,I++R⟩ := by cases v <;> rfl
  have h2 := erase v n (I++R)
  have h3 : run0 (table v) (preCost v) ⟨5,marker v,rep Z (n+shift v)++(I++R)⟩ =
      some (A v 0 (rep Z n++I++R)) := by
    rw [Nat.add_comm n (shift v),rep_add',List.append_assoc]
    simpa only [List.append_assoc] using prelude v (rep Z n++I++R)
  exact join0 (join0 h1 h2) h3

private theorem resetBlank (v : V) (n : Nat) :
    run0 (table v) (resetCost v n) (A v n []) = some (A v 0 (rep Z n++[true])) := by
  have h1 : run0 (table v) 1 (A v n []) =
      some ⟨5,rep P (n+shift v)++marker v,[true]⟩ := by cases v <;> rfl
  have h2 := erase v n [true]
  have h3 : run0 (table v) (preCost v) ⟨5,marker v,rep Z (n+shift v)++[true]⟩ =
      some (A v 0 (rep Z n++[true])) := by
    rw [Nat.add_comm n (shift v),rep_add',List.append_assoc]
    exact prelude v _
  exact join0 (join0 h1 h2) h3

def phase (v : V) (n : Nat) : Z0 := A v 0 (rep Z (n+initial v)++[true])
def entryTime : V → Nat | .rf => 29 | .lc => 29 | .rb => 27 | .re => 17 | .lcre => 33 | .rbre => 27
def epoch (v : V) (n : Nat) : Nat := cost (resetCost v) (putCost v) (n+initial v)+putCost v+resetCost v (n+initial v+1)

theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase v 0) := by
  cases v <;> rfl

theorem growth (v : V) (n : Nat) :
    run0 (table v) (epoch v n) (phase v n) = some (phase v (n+1)) := by
  have h1 := counter (table v) (A v) Z I (resetCost v) (putCost v) (reset v) (put1 v) (n+initial v) [true]
  have h2 := putTop v (n+initial v)
  have h3 := resetBlank v (n+initial v+1)
  have H := join0 (join0 h1 h2) h3
  have e : n+1+initial v=n+initial v+1 := by omega
  simpa only [phase,epoch,e] using H

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (phase v) (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch,resetCost];omega) (growth v) m hm

#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2RE1RDCounter
