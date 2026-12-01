import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCOneRDSweep
open BB6Coverage BB6Coverage.Agent31Pump

/-- 1RB---1RC0LE0RD1LC1LB1RD0RF0LB1RF0RA; A1 is unassigned. -/
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,1⟩)
  | 5,false => some (some ⟨true,true,5⟩)
  | 5,true => some (some ⟨false,true,0⟩)
  | _,_ => none

def P : List Bool := [false,false,true,false,false,false,false,false,true,false,false]
def Q : List Bool := [false,true,true,true,true,true,false,true,false,true,true]
def U : List Bool := [false,true,true,true,false]
def S : List Bool := [false,true,true,true,true,true]
def O : List Bool := [false,false,false,false,true,false,false,false,false,false,true]
def F : List Bool := [false,false,true,false,false,false,false,false,true]
def rf : List Bool := [true,false]
def X0 : List Bool := [false,false,true]
def X1 : List Bool := [false,false,true,false,false,false,false,false,true,true]
def X2 : List Bool := [false,false,true,false,false,false,false,false,true,false,false,true]

def phase (n : Nat) (X : List Bool) : Z0 :=
  ⟨0,[false]++U,rep P n++X⟩

theorem rightOne (L R : List Bool) :
    run0 table 37 ⟨0,[false]++L,P++R⟩ =
      some ⟨0,[false]++Q++L,R⟩ := by rfl

theorem right (n : Nat) (X : List Bool) :
    run0 table (37*n) (phase n X) =
      some ⟨0,[false]++rep Q n++U,X⟩ := by
  simpa only [phase,List.nil_append] using
    (sweepR table 0 [false] [] P Q 37 (by intro L R; exact rightOne L R) n U X)

theorem turn0 (n : Nat) :
    run0 table 74 ⟨0,[false]++rep Q n++U,X0⟩ =
      some ⟨0,[false]++S++rep Q n++U,rf++[true]⟩ := by cases n <;> rfl

theorem turn1 (n : Nat) :
    run0 table 78 ⟨0,[false]++rep Q n++U,X1⟩ =
      some ⟨0,[false]++S++rep Q n++U,rf++[false,false,true]⟩ := by cases n <;> rfl

theorem turn2 (n : Nat) :
    run0 table 116 ⟨0,[false]++rep Q n++U,X2⟩ =
      some ⟨0,[false]++S++rep Q n++U,rf++[false,false,false,false,true]⟩ := by cases n <;> rfl

theorem leftOne (n : Nat) (R : List Bool) :
    run0 table 109 ⟨0,[false]++S++rep Q (n+1)++U,rf++R⟩ =
      some ⟨0,[false]++S++rep Q n++U,rf++O++R⟩ := by cases n <;> rfl

theorem left (n : Nat) (R : List Bool) :
    run0 table (109*n) ⟨0,[false]++S++rep Q n++U,rf++R⟩ =
      some ⟨0,[false]++S++U,rf++rep O n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h := join0 (leftOne n R) (by
      simpa only [List.append_assoc] using ih (O++R))
    rw [Nat.mul_succ,Nat.add_comm (109*n) 109]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep O n) O R,rep_snoc O n] using h

theorem finish (R : List Bool) :
    run0 table 77 ⟨0,[false]++S++U,rf++R⟩ =
      some ⟨0,[false]++U,F++R⟩ := by rfl

theorem frontRep (n : Nat) : F ++ rep O n = rep P n ++ F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      F ++ rep O (n+1) = (F++O)++rep O n := by simp only [rep,List.append_assoc]
      _ = P ++ (F++rep O n) := by rw [show F++O=P++F by rfl,List.append_assoc]
      _ = rep P (n+1) ++ F := by rw [ih]; simp only [rep,List.append_assoc]

theorem leftFinish (n : Nat) (R : List Bool) :
    run0 table (109*n+77) ⟨0,[false]++S++rep Q n++U,rf++R⟩ =
      some ⟨0,[false]++U,rep P n++F++R⟩ := by
  have h := join0 (left n R) (finish (rep O n++R))
  simpa only [← List.append_assoc F (rep O n) R,frontRep n] using h

theorem phase0 (n : Nat) :
    run0 table (146*n+151) (phase n X0) = some (phase n X1) := by
  have h := join0 (join0 (right n X0) (turn0 n)) (leftFinish n [true])
  have ht : 37*n+74+(109*n+77)=146*n+151 := by omega
  rw [ht] at h
  simpa only [phase,List.append_assoc,show F++[true]=X1 by rfl] using h

theorem phase1 (n : Nat) :
    run0 table (146*n+155) (phase n X1) = some (phase n X2) := by
  have h := join0 (join0 (right n X1) (turn1 n)) (leftFinish n [false,false,true])
  have ht : 37*n+78+(109*n+77)=146*n+155 := by omega
  rw [ht] at h
  simpa only [phase,List.append_assoc,show F++[false,false,true]=X2 by rfl] using h

theorem phase2 (n : Nat) :
    run0 table (146*n+193) (phase n X2) = some (phase (n+1) X0) := by
  have h := join0 (join0 (right n X2) (turn2 n)) (leftFinish n [false,false,false,false,true])
  have ht : 37*n+116+(109*n+77)=146*n+193 := by omega
  rw [ht] at h
  simpa only [phase,List.append_assoc,show F++[false,false,false,false,true]=P++X0 by rfl,
    ← List.append_assoc (rep P n) P X0,rep_snoc P n,← rep] using h

def family (k : Nat) : Z0 := phase k X0
theorem entry : run0 table 86 ⟨0,[],[]⟩ = some (family 0) := by rfl

theorem growth (k : Nat) :
    run0 table (438*k+499) (family k) = some (family (k+1)) := by
  have h := join0 (join0 (phase0 k) (phase1 k)) (phase2 k)
  have ht : 146*k+151+(146*k+155)+(146*k+193)=438*k+499 := by omega
  rw [ht] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 86 (fun k => 438*k+499) entry
    (by intro k; omega) growth m hm

#print axioms phase2
#print axioms growth
#print axioms never
end BB6.Agent32Raw30OneLCOneRDSweep
