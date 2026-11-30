import Raw45CounterPump
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1RECounter
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent24Raw45CounterPump

/-- Nine one-hole cylinders sharing a framed counter of variable digit width. -/
inductive V where | lb0 | ld0 | rd0 | ld1 | ra1 | rb1 | rc1 | rd1 | er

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
    | .lb0 => ⟨false,false,1⟩ | .ld0 => ⟨false,false,3⟩
    | .rd0 => ⟨false,true,3⟩ | .ld1 => ⟨true,false,3⟩
    | .ra1 => ⟨true,true,0⟩ | .rb1 => ⟨true,true,1⟩
    | .rc1 => ⟨true,true,2⟩ | .rd1 => ⟨true,true,3⟩
    | .er => ⟨true,true,1⟩))
  | (5,false) => some (some (match v with
    | .er => ⟨false,true,4⟩ | _ => ⟨false,true,0⟩))
  | (5,true) => some (some ⟨false,false,5⟩)
  | _ => none

def width : V → Nat
  | .lb0 => 4 | .ld0 => 3 | .rd0 => 2 | .ld1 => 5 | .ra1 => 5
  | .rb1 => 4 | .rc1 => 3 | .rd1 => 6 | .er => 4
def putCost : V → Nat
  | .lb0 => 10 | .ld0 => 9 | .rd0 => 6 | .ld1 => 11 | .ra1 => 9
  | .rb1 => 8 | .rc1 => 7 | .rd1 => 12 | .er => 8
def turnCost : V → Nat | .er => 11 | _ => 9
def entryTime : V → Nat
  | .lb0 => 32 | .ld0 => 31 | .rd0 => 28 | .ld1 => 33 | .ra1 => 31
  | .rb1 => 30 | .rc1 => 29 | .rd1 => 34 | .er => 32

def U (n : Nat) := rep [true] n
def O (n : Nat) := rep [false] n
def Z (v : V) := O (width v)
def I (v : V) := true :: O (width v-1)
def A (v : V) (n : Nat) (R : List Bool) : Z0 :=
  ⟨4,R.headD false :: (U (width v*n+4)++[false]),R.tail⟩

private theorem repAdd (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add]; simp only [rep,ih,List.append_assoc]

private theorem repMult (P : List Bool) (w n : Nat) : rep (rep P w) n = rep P (w*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,Nat.mul_succ,Nat.add_comm (w*n),repAdd]

private theorem zeroWord (v : V) (R : List Bool) : Z v++R = false :: (O (width v-1)++R) := by
  cases v <;> rfl

private theorem putRaw (v : V) (L R : List Bool) :
    run0 (table v) (putCost v) ⟨4,true::(U 4++L),O (width v-1)++R⟩ =
      some ⟨4,R.headD false :: (U (width v+4)++L),R.tail⟩ := by
  cases v <;> rfl
private theorem putLastRaw (v : V) (L : List Bool) :
    run0 (table v) (putCost v) ⟨4,true::(U 4++L),[]⟩ =
      some ⟨4,false :: (U (width v+4)++L),[]⟩ := by
  cases v <;> rfl

private theorem put (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (putCost v) (A v n (I v++R)) = some (A v (n+1) R) := by
  have h := putRaw v (U (width v*n)++[false]) R
  have e : width v*(n+1)+4 = (width v+4)+width v*n := by rw [Nat.mul_succ]; omega
  have f : width v*n+4 = 4+width v*n := by omega
  simp only [A,I,List.cons_append,List.headD_cons,List.tail_cons,e,f,U,repAdd,List.append_assoc] at h ⊢
  exact h

private theorem putLast (v : V) (n : Nat) :
    run0 (table v) (putCost v) (A v n [true]) = some (A v (n+1) []) := by
  have h := putLastRaw v (U (width v*n)++[false])
  have e : width v*(n+1)+4 = (width v+4)+width v*n := by rw [Nat.mul_succ]; omega
  have f : width v*n+4 = 4+width v*n := by omega
  simp only [A,List.headD_cons,List.tail_cons,List.headD_nil,List.tail_nil,e,f,U,repAdd,List.append_assoc] at h ⊢
  exact h

private theorem enterF (v : V) (L R : List Bool) :
    run0 (table v) 1 ⟨4,false::L,R⟩ = some ⟨5,L,true::R⟩ := by cases v <;> rfl
private theorem packet (v : V) (L R : List Bool) :
    run0 (table v) 1 ⟨5,[true]++L,R⟩ = some ⟨5,L,[false]++R⟩ := by cases v <;> rfl
private theorem turn (v : V) (R : List Bool) :
    run0 (table v) (turnCost v) ⟨5,[false],O 4++R⟩ = some (A v 0 R) := by cases v <;> rfl

def resetCost (v : V) (n : Nat) := 1+(width v*n+4)+turnCost v

private theorem resetCore (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) ⟨4,false::(U (width v*n+4)++[false]),R⟩ =
      some (A v 0 (O (width v*n)++[true]++R)) := by
  have h1 := enterF v (U (width v*n+4)++[false]) R
  have h2 : run0 (table v) (width v*n+4) ⟨5,U (width v*n+4)++[false],true::R⟩ =
      some ⟨5,[false],O (width v*n+4)++(true::R)⟩ := by
    simpa only [U,O,List.nil_append,Nat.one_mul] using
      sweepL (table v) 5 [] [] [true] [false] 1 (packet v) (width v*n+4) [false] (true::R)
  have e : O (width v*n+4)++(true::R) = O 4++(O (width v*n)++[true]++R) := by
    rw [show width v*n+4=4+width v*n by omega]
    simp only [O,repAdd,List.append_assoc,List.cons_append,List.nil_append]
  rw [e] at h2
  exact join0 (join0 h1 h2) (turn v _)

private theorem reset (v : V) (n : Nat) (R : List Bool) :
    run0 (table v) (resetCost v n) (A v n (Z v++R)) = some (A v 0 (rep (Z v) n++I v++R)) := by
  rw [zeroWord]
  have h := resetCore v n (O (width v-1)++R)
  simpa only [A,Z,I,O,repMult,List.headD_cons,List.tail_cons,List.cons_append,List.nil_append,List.append_assoc] using h

private theorem overflow (v : V) (n : Nat) :
    run0 (table v) (resetCost v n) (A v n []) = some (A v 0 (rep (Z v) n++[true])) := by
  have h := resetCore v n []
  simpa only [A,Z,O,repMult,List.headD_nil,List.tail_nil,List.append_nil] using h

def phase (v : V) (n : Nat) := A v (n+1) []
def epoch (v : V) (n : Nat) := resetCost v (n+1)+cost (resetCost v) (putCost v) (n+1)+putCost v

theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase v 0) := by cases v <;> rfl

theorem growth (v : V) (n : Nat) : run0 (table v) (epoch v n) (phase v n) = some (phase v (n+1)) :=
  join0 (join0 (overflow v (n+1)) (counter (table v) (A v) (Z v) (I v) (resetCost v) (putCost v) (reset v) (put v) (n+1) [true])) (putLast v (n+1))

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (phase v) (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch,resetCost]; omega) (growth v) m hm

#print axioms reset
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1RECounter
