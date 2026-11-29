import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1LCCounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45CounterPump

/-- Three one-hole cylinders with a two-pass binary countdown. -/
inductive V where | ra | rb | rd

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,false,2⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨true,true,4⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,true) => some (some ⟨false,false,5⟩)
  | (5,false) => some (some ⟨false,true,match v with | .ra => 0 | .rb => 1 | .rd => 3⟩)
  | (5,true) => some (some ⟨true,false,5⟩)
  | _ => none

def I : List Bool := [true,true]
def O : List Bool := [false,true]
def base : V → List Bool | .rb => [true] | _ => [true,true]
def baseCost : V → Nat | .rb => 1 | _ => 2
def turnCost : V → Nat | .ra => 5 | .rb => 2 | .rd => 3

def A (v : V) (n : Nat) (R : List Bool) : Z0 :=
  ⟨0,R.headD false::(rep I n++base v++[false]),R.tail⟩

private theorem put0 (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) 2 (A v n (O++R)) = some (A v (n+1) R) := by rfl

private theorem enterReset (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) 3 (A v n (true::R)) =
      some ⟨5,rep I n++base v++[false],false::R⟩ := by
  cases n <;> cases v <;> rfl

private theorem packet (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨5,I++L,R⟩ = some ⟨5,L,I++R⟩ := by rfl

private theorem sweepBase (v : V) (R : List Bool) :
    run0 (table v) (baseCost v) ⟨5,base v++[false],R⟩ =
      some ⟨5,[false],base v++R⟩ := by cases v <;> rfl

private theorem turn (v : V) (R : List Bool) :
    run0 (table v) (turnCost v) ⟨5,[false],base v++R⟩ =
      some (A v 0 R) := by cases v <;> rfl

def drainCost (v : V) (n : Nat) : Nat := 2*n+baseCost v+turnCost v
private theorem drain (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (drainCost v n) ⟨5,rep I n++base v++[false],R⟩ =
      some (A v 0 (rep I n++R)) := by
  have h1 : run0 (table v) (2*n) ⟨5,rep I n++base v++[false],R⟩ =
      some ⟨5,base v++[false],rep I n++R⟩ := by
    simpa only [List.nil_append,List.append_assoc] using
      sweepL (table v) 5 [] [] I I 2 (packet v) n (base v++[false]) R
  exact join0 (join0 h1 (sweepBase v (rep I n++R))) (turn v (rep I n++R))

def resetCost (v : V) (n : Nat) : Nat := 3+drainCost v n
private theorem reset (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A v n (true::R)) =
      some (A v 0 (rep I n++false::R)) :=
  join0 (enterReset v n R) (drain v n (false::R))

def countCost (v : V) (m : Nat) : Nat := cost (resetCost v) 2 m
private theorem countDown (v : V) (m : Nat) (R : List Bool) :
    run0 (table v) (countCost v m) (A v 0 (rep I m++R)) = some (A v m R) := by
  apply counter (table v) (A v) I O (resetCost v) 2 _ (put0 v) m R
  intro k S
  simpa only [I,O,List.append_assoc,List.cons_append,List.nil_append] using reset v k (true::S)

def offset : V → Nat | .rb => 2 | _ => 1
def phase (v : V) (n : Nat) : Z0 :=
  ⟨0,I++rep I (n+offset v)++base v++[false],[]⟩
def entryTime : V → Nat | .ra => 35 | .rb => 30 | .rd => 31

private theorem blankPrelude (v : V) (L : List Bool) :
    run0 (table v) 4 ⟨0,I++L,[]⟩ = some ⟨5,L,[true,false]⟩ := by cases v <;> rfl
private theorem resetBlank (v : V) (n : Nat) :
    run0 (table v) (4+drainCost v (n+offset v)) (phase v n) =
      some (A v 0 (rep I (n+offset v)++[true,false])) := by
  have h1 : run0 (table v) 4 (phase v n) =
      some ⟨5,rep I (n+offset v)++base v++[false],[true,false]⟩ := by
    simpa only [phase,List.append_assoc] using blankPrelude v (rep I (n+offset v)++base v++[false])
  exact join0 h1 (drain v (n+offset v) [true,false])
private theorem overflowPacket (v : V) (L : List Bool) :
    run0 (table v) 7 ⟨0,false::L,[false]⟩ = some ⟨0,I++I++L,[]⟩ := by rfl
private theorem overflow (v : V) (n : Nat) :
    run0 (table v) 7 (A v (n+offset v) [false,false]) = some (phase v (n+1)) := by
  have h : n+1+offset v = n+offset v+1 := by omega
  simpa only [phase,h,rep,List.append_assoc,A,List.headD_cons,List.tail_cons] using
    overflowPacket v (rep I (n+offset v)++base v++[false])

def epoch (v : V) (n : Nat) : Nat :=
  4+drainCost v (n+offset v)+countCost v (n+offset v)+resetCost v (n+offset v)+countCost v (n+offset v)+7

theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase v 0) := by
  cases v <;> rfl

theorem growth (v : V) (n : Nat) :
    run0 (table v) (epoch v n) (phase v n) = some (phase v (n+1)) := by
  have h1 := resetBlank v n
  have h2 := countDown v (n+offset v) [true,false]
  have h3 := reset v (n+offset v) [false]
  have h4 := countDown v (n+offset v) [false,false]
  have h5 := overflow v n
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) h5

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (phase v) (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch]; omega) (growth v) m hm

#print axioms entry
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1LCCounter
