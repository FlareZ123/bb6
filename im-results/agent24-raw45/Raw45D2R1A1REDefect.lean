import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1REDefect
open BB6Coverage BB6Coverage.Agent31Pump

inductive V where | zero | ra | re

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,5⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨(match v with | .zero => false | _ => true),false,2⟩)
  | (5,false) => some (some ⟨false,true,(match v with | .re => 4 | _ => 0)⟩)
  | (5,true) => some (some ⟨true,false,2⟩)
  | _ => none

def base : V → Nat | .re => 1 | _ => 0
def sentinel : V → Bool | .zero => false | _ => true
def increment : V → Nat | .zero => 1 | _ => 2
def start : V → Nat | .zero => 1 | _ => 2
def entryTime : V → Nat | .zero => 29 | .ra => 41 | .re => 45
def U := [true,true]
def Z := [true,false]
def Q (n : Nat) (R : List Bool) : Z0 := ⟨0,false::(rep U n++[false]),R⟩
def C (n : Nat) (R : List Bool) : Z0 := ⟨2,rep U n++[true,false],R⟩
def P (n : Nat) : Z0 := ⟨0,rep U (n+2)++[false],[]⟩
private theorem repAdd (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add];simp only [rep,ih,List.append_assoc]
private theorem packetA (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨0,[false]++L,Z++R⟩ = some ⟨0,[false]++U++L,R⟩ := by cases v <;> rfl
private theorem readPairs (v : V) (k n : Nat) (R : List Bool) :
    run0 (table v) (2*n) (Q k (rep Z n++R)) = some (Q (n+k) R) := by
  have h := sweepR (table v) 0 [false] [] Z U 2 (packetA v) n (rep U k++[false]) R
  simpa only [Q,repAdd,List.nil_append,List.cons_append,List.append_assoc] using h
private theorem packetC (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨2,U++L,R⟩ = some ⟨2,L,Z++R⟩ := by cases v <;> rfl
private theorem drainOdd (v : V) (k n : Nat) (R : List Bool) :
    run0 (table v) (2*k) (C (k+n) R) = some (C n (rep Z k++R)) := by
  have h := sweepL (table v) 2 [] [] U Z 2 (packetC v) k (rep U n++[true,false]) R
  simpa only [C,repAdd,List.nil_append,List.append_assoc] using h
private theorem enterC (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) 2 (Q k (false::true::R)) = some (C (k+1) R) := by
  have e : rep U (k+1)++[true,false] = [true,true,true]++(rep U k++[false]) := by
    rw [rep,← List.append_assoc,← rep_snoc U k]
    simp only [U,List.cons_append,List.nil_append,List.append_assoc]
    induction k with
    | zero => rfl
    | succ k ih => simp only [rep,List.cons_append,List.nil_append] at ih ⊢; rw [ih]
  rw [C,e]
  cases v <;> rfl
private theorem finishC (v : V) (R : List Bool) :
    run0 (table v) (4+6*base v) (C (base v+1) R) = some (Q (base v) (Z++R)) := by cases v <;> rfl
private theorem shift (v : V) (k : Nat) (R : List Bool) :
    run0 (table v) (4*k+6+6*base v)
      (Q (base v) (rep Z k++(false::true::false::R))) = some (Q (base v) (rep Z (k+1)++false::R)) := by
  have h1 := readPairs v (base v) k (false::true::false::R)
  have h2 := enterC v (k+base v) (false::R)
  have h3 := drainOdd v k (base v+1) (false::R)
  have h4 := finishC v (rep Z k++false::R)
  have h := join0 (join0 (join0 h1 h2) (by simpa only [show k+base v+1=k+(base v+1) by omega] using h3)) h4
  simpa only [rep,List.append_assoc,show 2*k+2+2*k+(4+6*base v)=4*k+6+6*base v by omega] using h

/-- Transport a single zero defect across all remaining alternating pairs. -/
def loopCost (v : V) (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 4*k+6+6*base v+loopCost v (k+1) j
private theorem loop (v : V) (k j : Nat) (R : List Bool) :
    run0 (table v) (loopCost v k j) (Q (base v) (rep Z k++false::(rep Z j++R))) =
      some (Q (base v) (rep Z (k+j)++false::R)) := by
  induction j generalizing k with
  | zero => simp only [loopCost,rep,List.nil_append,Nat.add_zero,run0]
  | succ j ih =>
    have h1 := shift v k (rep Z j++R)
    have h2 := ih (k+1)
    have h := join0 h1 h2
    simpa only [loopCost,rep,Z,List.cons_append,List.nil_append,List.append_assoc,show k+1+j=k+(j+1) by omega] using h

private theorem enterDrain (v : V) (n : Nat) :
    run0 (table v) 2 (P n) = some ⟨2,rep U (n+2)++[false],[sentinel v]⟩ := by cases v <;> rfl
private theorem drainAll (v : V) (n : Nat) :
    run0 (table v) (2+2*(n+2)) (P n) = some ⟨2,[false],rep Z (n+2)++[sentinel v]⟩ := by
  have h := sweepL (table v) 2 [] [] U Z 2 (packetC v) (n+2) [false] [sentinel v]
  simpa only [List.nil_append] using join0 (enterDrain v n) (by simpa only [List.nil_append] using h)
private def beginCost (v : V) : Nat := 7+4*base v
private theorem begin (v : V) (R : List Bool) :
    run0 (table v) (beginCost v) ⟨2,[false],Z++Z++R⟩ = some (Q (base v) (rep Z (1-base v)++false::R)) := by cases v <;> rfl
private theorem stage (v : V) (n : Nat) :
    run0 (table v) (2+2*(n+2)+beginCost v+loopCost v (1-base v) n+2*(1-base v+n)) (P n) =
      some (Q (n+1) [false,sentinel v]) := by
  have h1 := drainAll v n
  have e : rep Z (n+2)++[sentinel v] = Z++Z++(rep Z n++[sentinel v]) := by simp only [rep,List.append_assoc]
  rw [e] at h1
  have h2 := begin v (rep Z n++[sentinel v])
  have h3 := loop v (1-base v) n [sentinel v]
  have h4 := readPairs v (base v) (1-base v+n) [false,sentinel v]
  have e2 : 1-base v+n+base v=n+1 := by cases v <;> simp [base] <;> omega
  rw [e2] at h4
  exact join0 (join0 (join0 h1 h2) h3) h4

private theorem endZero (n : Nat) :
    run0 (table .zero) 7 (Q (n+1) [false,false]) = some (P (n+1)) := by
  have h : ∀ L : List Bool, run0 (table .zero) 7 ⟨0,false::L,[false,false]⟩ = some ⟨0,[true,true,true,true]++L,[]⟩ := by intro L; rfl
  simpa only [Q,P,rep,U,List.cons_append,List.nil_append,List.append_assoc] using h (rep U (n+1)++[false])
private theorem endOne (v : V) (n : Nat) (hv : sentinel v = true) :
    run0 (table v) (2+2*(n+1-base v)+ (4+6*base v)+2*(n+2-base v)+7) (Q (n+1) [false,true]) = some (P (n+2)) := by
  have h1 := enterC v (n+1) []
  have e : n+1+1=(n+1-base v)+(base v+1) := by cases v <;> simp [base] <;> omega
  rw [e] at h1
  have h2 := drainOdd v (n+1-base v) (base v+1) []
  have h3 := finishC v (rep Z (n+1-base v)++[])
  have h4 := readPairs v (base v) (n+2-base v) []
  have e1 : Z++(rep Z (n+1-base v)++[]) = rep Z (n+2-base v)++[] := by
    have h : n+2-base v=(n+1-base v)+1 := by cases v <;> simp [base] <;> omega
    rw [h];simp only [rep,List.append_assoc]
  rw [e1] at h3
  have e2 : n+2-base v+base v=n+2 := by cases v <;> simp [base] <;> omega
  rw [e2] at h4
  have raw : ∀ L : List Bool, run0 (table v) 7 ⟨0,false::L,[]⟩ = some ⟨0,[true,true,true,true]++L,[]⟩ := by intro L; cases v <;> rfl
  have h5 : run0 (table v) 7 (Q (n+2) []) = some (P (n+2)) := by
    simpa only [Q,P,rep,U,List.cons_append,List.nil_append,List.append_assoc] using raw (rep U (n+2)++[false])
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) h5

def tailCost (v : V) (n : Nat) := if sentinel v then 2+2*(n+1-base v)+(4+6*base v)+2*(n+2-base v)+7 else 7
def stepCost (v : V) (n : Nat) := 2+2*(n+2)+beginCost v+loopCost v (1-base v) n+2*(1-base v+n)+tailCost v n
theorem step (v : V) (n : Nat) : run0 (table v) (stepCost v n) (P n) = some (P (n+increment v)) := by
  cases v with
  | zero => exact join0 (stage .zero n) (endZero n)
  | ra => exact join0 (stage .ra n) (endOne .ra n rfl)
  | re => exact join0 (stage .re n) (endOne .re n rfl)
def phase (v : V) (n : Nat) := P (start v+increment v*n)
def epoch (v : V) (n : Nat) := stepCost v (start v+increment v*n)
theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase v 0) := by cases v <;> rfl
theorem growth (v : V) (n : Nat) : run0 (table v) (epoch v n) (phase v n) = some (phase v (n+1)) := by
  have h := step v (start v+increment v*n)
  simpa only [phase,epoch,Nat.mul_succ,← Nat.add_assoc] using h

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (phase v) (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch,stepCost]; omega) (growth v) m hm

#print axioms loop
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1REDefect
