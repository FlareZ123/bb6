import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1REResidue
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45CounterPump

/-- Two counters with a two-zero residue preceding the terminal one.
The residue induces two complete binary countdowns before the next epoch. -/
inductive V where | ld | ra

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (4,true) => some (some (match v with
    | .ld => ⟨true,false,3⟩ | .ra => ⟨true,true,0⟩))
  | (5,false) => some (some ⟨false,true,1⟩)
  | (5,true) => some (some ⟨false,false,5⟩)
  | _ => none

def putCost : V → Nat | .ld => 11 | .ra => 9
def entryTime : V → Nat | .ld => 37 | .ra => 35
def U (n : Nat) := rep [true] n
def O (n : Nat) := rep [false] n
def Z := [false,false,false,false,false]
def I := [true,false,false,false,false]
def A (n : Nat) (R : List Bool) : Z0 :=
  ⟨4,R.headD false :: (U (5*n+3)++[false]),R.tail⟩

private theorem repAdd (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]
private theorem repMult (P : List Bool) (w n : Nat) : rep (rep P w) n = rep P (w*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,Nat.mul_succ,Nat.add_comm (w*n),repAdd]
private theorem zeros (n : Nat) : rep Z n = O (5*n) := repMult [false] 5 n

private theorem putRaw (v : V) (L R : List Bool) :
    run0 (table v) (putCost v) ⟨4,true::(U 3++L),[false,false,false,false]++R⟩ =
      some ⟨4,R.headD false :: (U 8++L),R.tail⟩ := by cases v <;> rfl
private theorem put (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (putCost v) (A n (I++R)) = some (A (n+1) R) := by
  have h := putRaw v (U (5*n)++[false]) R
  have e : 5*(n+1)+3 = 8+5*n := by omega
  have f : 5*n+3 = 3+5*n := by omega
  simp only [A,I,List.cons_append,List.headD_cons,List.tail_cons,e,f,U,repAdd,List.append_assoc] at h ⊢
  exact h

private theorem enterF (v : V) (L R : List Bool) :
    run0 (table v) 1 ⟨4,false::L,R⟩ = some ⟨5,L,true::R⟩ := by cases v <;> rfl
private theorem packet (v : V) (L R : List Bool) :
    run0 (table v) 1 ⟨5,[true]++L,R⟩ = some ⟨5,L,[false]++R⟩ := by cases v <;> rfl
private theorem turn (v : V) (R : List Bool) :
    run0 (table v) 8 ⟨5,[false],O 3++R⟩ = some (A 0 R) := by cases v <;> rfl
private theorem resetCore (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (n+12) ⟨4,false::(U (n+3)++[false]),R⟩ =
      some (A 0 (O n++[true]++R)) := by
  have h1 := enterF v (U (n+3)++[false]) R
  have h2 : run0 (table v) (n+3) ⟨5,U (n+3)++[false],true::R⟩ =
      some ⟨5,[false],O (n+3)++(true::R)⟩ := by
    simpa only [U,O,List.nil_append,Nat.one_mul] using
      sweepL (table v) 5 [] [] [true] [false] 1 (packet v) (n+3) [false] (true::R)
  have e : O (n+3)++(true::R) = O 3++(O n++[true]++R) := by
    rw [show n+3=3+n by omega]
    simp only [O,repAdd,List.append_assoc,List.cons_append,List.nil_append]
  rw [e] at h2
  have h := join0 (join0 h1 h2) (turn v _)
  simpa only [show 1+(n+3)+8=n+12 by omega] using h

def resetCost (n : Nat) := 5*n+12
private theorem reset (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost n) (A n (Z++R)) = some (A 0 (rep Z n++I++R)) := by
  have h := resetCore v (5*n) ([false,false,false,false]++R)
  rw [zeros]
  simpa only [resetCost,A,zeros,Z,I,List.headD_cons,List.tail_cons,List.cons_append,List.nil_append,List.append_assoc] using h

def phase (n : Nat) : Z0 := ⟨4,false::(U (5*(n+1))++[false]),[]⟩
private theorem overflow (v : V) (n : Nat) :
    run0 (table v) (5*n+14) (phase n) = some (A 0 (rep Z n++[false,false,true])) := by
  have h := resetCore v (5*n+2) []
  have e : 5*(n+1)=5*n+2+3 := by omega
  have f : O (5*n+2)++[true] = O (5*n)++[false,false,true] := by
    simp only [O,repAdd,List.append_assoc];rfl
  simpa only [phase,e,zeros,List.append_nil,f,show 5*n+2+12=5*n+14 by omega] using h
private theorem lastReset (v : V) (n : Nat) :
    run0 (table v) (resetCost n) (A n [false,false,true]) = some (A 0 (rep Z n++[true,false,true])) := by
  simpa only [resetCost,A,zeros,List.headD_cons,List.tail_cons,List.cons_append,List.nil_append,List.append_assoc] using resetCore v (5*n) [false,true]
private theorem lastRaw (v : V) (L : List Bool) :
    run0 (table v) (putCost v+2) ⟨4,true::(U 3++L),[false,true]⟩ =
      some ⟨4,false::(U 10++L),[]⟩ := by cases v <;> rfl
private theorem lastPut (v : V) (n : Nat) :
    run0 (table v) (putCost v+2) (A n [true,false,true]) = some (phase (n+1)) := by
  have h := lastRaw v (U (5*n)++[false])
  have e : 5*(n+1+1)=10+5*n := by omega
  have f : 5*n+3=3+5*n := by omega
  simp only [A,phase,e,f,U,repAdd,List.headD_cons,List.tail_cons,List.append_assoc] at h ⊢
  exact h

def epoch (v : V) (n : Nat) := 5*n+14+cost resetCost (putCost v) n+resetCost n+cost resetCost (putCost v) n+(putCost v+2)
theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase 0) := by cases v <;> rfl
theorem growth (v : V) (n : Nat) : run0 (table v) (epoch v n) (phase n) = some (phase (n+1)) :=
  join0 (join0 (join0 (join0 (overflow v n) (counter (table v) A Z I resetCost (putCost v) (reset v) (put v) n [false,false,true])) (lastReset v n)) (counter (table v) A Z I resetCost (putCost v) (reset v) (put v) n [true,false,true])) (lastPut v n)

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) phase (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch]; omega) (growth v) m hm

#print axioms reset
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1REResidue
