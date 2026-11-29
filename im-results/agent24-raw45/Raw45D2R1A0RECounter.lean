import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A0RECounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45CounterPump

/-- Four exact one-hole cylinders of Raw45 B1=1RA, A1=0RC, C1=1LE.
    Source candidate, not a kernel-accepted theorem yet. -/
inductive V where | rd | alt | ra | rc

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨false,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => match v with
    | .fc => some (some ⟨true,false,2⟩)
    | _ => none
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some (match v with
    | .ec => ⟨false,false,5⟩
    | .ed => ⟨false,true,3⟩
    | .fc => ⟨false,true,5⟩))
  | (4,true) => some (some (match v with
    | .ec => ⟨true,false,4⟩
    | _ => ⟨true,false,5⟩))
  | (5,false) => some (some (match v with
    | .ec => ⟨false,true,2⟩
    | .ed => ⟨false,false,4⟩
    | .fc => ⟨false,false,2⟩))
  | (5,true) => match v with
    | .fc => none
    | _ => some (some ⟨true,false,4⟩)
  | _ => none

def I : List Bool := [true,true]
def marker : V → List Bool | .ec => [false,false] | _ => [false]
def startSweep : V → Fin 6 | .ec => 5 | .ed => 4 | .fc => 2
def sweepState : V → Fin 6 | .fc => 2 | _ => 4
def turnCost : V → Nat | .ec => 4 | _ => 2
def preCost : V → Nat | .ed => 18 | _ => 20

/-- Abstract digits are LSB-first, physically 1b, followed by sentinel 101.
    B scans the first 1, so the right zipper begins with its second bit. -/
def tailCode : List Bool → List Bool
  | [] => [false,true]
  | b::bs => b::true::tailCode bs

def A (v : V) (n : Nat) (R : List Bool) : Z0 :=
  ⟨1,rep I (n+1)++marker v,tailCode R⟩

private theorem codeRep (n : Nat) (R : List Bool) :
    tailCode (rep [true] n++R) = rep I n++tailCode R := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep,I,List.cons_append,List.nil_append,tailCode,ih]

private theorem put0 (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) 2 (A v n ([false]++R)) = some (A v (n+1) R) := by
  cases v <;> rfl

private theorem enterReset (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) 4 (A v n ([true]++R)) =
      some ⟨startSweep v,rep I (n+1)++marker v,[false,true]++tailCode R⟩ := by
  cases v <;> rfl

private theorem enterSweep (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨startSweep v,I++L,R⟩ = some ⟨sweepState v,L,I++R⟩ := by
  cases v <;> rfl

private theorem packet (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨sweepState v,I++L,R⟩ =
      some ⟨sweepState v,L,I++R⟩ := by cases v <;> rfl

private theorem turn (v : V) (R : List Bool) :
    run0 (table v) (turnCost v) ⟨sweepState v,marker v,I++R⟩ =
      some ⟨1,I++marker v,R⟩ := by cases v <;> rfl

def drainCost (v : V) (n : Nat) : Nat := 2+2*n+turnCost v
private theorem drain (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (drainCost v n) ⟨startSweep v,rep I (n+1)++marker v,R⟩ =
      some ⟨1,I++marker v,rep I n++R⟩ := by
  have h1 : run0 (table v) 2 ⟨startSweep v,rep I (n+1)++marker v,R⟩ =
      some ⟨sweepState v,rep I n++marker v,I++R⟩ := by
    simpa only [rep,List.append_assoc] using enterSweep v (rep I n++marker v) R
  have h2 : run0 (table v) (2*n) ⟨sweepState v,rep I n++marker v,I++R⟩ =
      some ⟨sweepState v,marker v,rep I n++(I++R)⟩ := by
    simpa only [List.nil_append] using
      sweepL (table v) (sweepState v) [] [] I I 2 (packet v) n (marker v) (I++R)
  have he : rep I n++(I++R) = I++(rep I n++R) := by
    rw [← List.append_assoc,rep_snoc,List.append_assoc]
  rw [he] at h2
  exact join0 (join0 h1 h2) (turn v (rep I n++R))

def resetCost (v : V) (n : Nat) : Nat := 4+drainCost v n
private theorem reset (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A v n ([true]++R)) =
      some (A v 0 (rep [true] n++[false]++R)) := by
  have H := join0 (enterReset v n R) (drain v n ([false,true]++tailCode R))
  simpa only [resetCost,A,rep,List.append_assoc,List.append_nil,
    List.cons_append,List.nil_append,codeRep,tailCode] using H

def countCost (v : V) (m : Nat) : Nat := cost (resetCost v) 2 m
private theorem countDown (v : V) (m : Nat) :
    run0 (table v) (countCost v m) (A v 0 (rep [true] m)) =
      some (A v m []) := by
  simpa only [countCost,List.append_nil] using
    counter (table v) (A v) [true] [false] (resetCost v) 2 (reset v) (put0 v) m []

private theorem prelude (v : V) (L : List Bool) :
    run0 (table v) (preCost v) ⟨1,rep I 3++L,[]⟩ =
      some ⟨startSweep v,rep I 5++L,[false,true]⟩ := by cases v <;> rfl
private theorem overflow (v : V) (n : Nat) :
    run0 (table v) 2 (A v n []) = some ⟨1,rep I (n+2)++marker v,[]⟩ := by
  cases v <;> rfl

def phase (v : V) (n : Nat) : Z0 := ⟨1,rep I (3*n+3)++marker v,[]⟩
def entryTime : V → Nat | .ec => 41 | .ed => 35 | .fc => 37
def epoch (v : V) (n : Nat) : Nat :=
  preCost v+drainCost v (3*n+4)+countCost v (3*n+4)+2

theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase v 0) := by
  cases v <;> rfl
theorem growth (v : V) (n : Nat) :
    run0 (table v) (epoch v n) (phase v n) = some (phase v (n+1)) := by
  have h1 : run0 (table v) (preCost v) (phase v n) =
      some ⟨startSweep v,rep I (3*n+5)++marker v,[false,true]⟩ := by
    simpa only [phase,rep,List.append_assoc] using prelude v (rep I (3*n)++marker v)
  have h2 : run0 (table v) (drainCost v (3*n+4))
      ⟨startSweep v,rep I (3*n+5)++marker v,[false,true]⟩ =
      some (A v 0 (rep [true] (3*n+4))) := by
    have H := drain v (3*n+4) [false,true]
    have hc := codeRep (3*n+4) []
    simp only [List.append_nil,tailCode] at hc
    simpa only [A,rep,List.append_nil,hc] using H
  have h3 := countDown v (3*n+4)
  have h4 := overflow v (3*n+4)
  have H := join0 (join0 (join0 h1 h2) h3) h4
  have he : 3*n+4+2 = 3*(n+1)+3 := by omega
  simpa only [epoch,phase,he] using H

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (phase v) (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch]; omega) (growth v) m hm

#print axioms countDown
#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A0RECounter
