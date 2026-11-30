import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1REAlternate
open BB6Coverage BB6Coverage.Agent31Pump

inductive V where | lf

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,5⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,5⟩)
  | (5,false) => some (some ⟨false,true,0⟩)
  | (5,true) => some (some ⟨true,false,2⟩)
  | _ => none

def base (_ : V) : Nat := 0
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


def p := table .lf
def oddPhase (n : Nat) : Z0 := ⟨0,true::(rep U (n+2)++[false]),[]⟩
private theorem enterEven (n : Nat) : run0 p 3 (P n) = some (C (n+1) [true,true]) := by
  have rot : ∀ k, rep U k++[true,false]=true::(rep U k++[false]) := by
    intro k;induction k with
    | zero => rfl
    | succ k ih => simp only [rep,U,List.cons_append,List.nil_append] at ih ⊢;rw [ih]
  rw [C,rot];rfl
private theorem enterOdd (n : Nat) : run0 p 3 (oddPhase n) = some ⟨2,rep U (n+2)++[false],[true,true]⟩ := by rfl
private theorem evenDrain (n : Nat) : run0 p (3+2*n+4) (P n) = some (Q 0 (rep Z (n+1)++[true,true])) := by
  have h1 := enterEven n
  have h2 := drainOdd .lf n 1 [true,true]
  have h3 := finishC .lf (rep Z n++[true,true])
  have h := join0 (join0 h1 h2) h3
  simpa only [p,base,rep,List.append_assoc] using h
private theorem evenOdd (n : Nat) : run0 p (3+2*n+4+2*(n+1)+2) (P n) = some (oddPhase n) := by
  have h1 := evenDrain n
  have h2 := readPairs .lf 0 (n+1) [true,true]
  simp only [Nat.add_zero] at h2
  have raw : ∀ L : List Bool, run0 p 2 ⟨0,false::L,[true,true]⟩ = some ⟨0,[true,true,true]++L,[]⟩ := by intro L;rfl
  have h3 : run0 p 2 (Q (n+1) [true,true]) = some (oddPhase n) := by
    simpa only [Q,oddPhase,rep,U,List.cons_append,List.nil_append,List.append_assoc] using raw (rep U (n+1)++[false])
  exact join0 (join0 h1 h2) h3
private theorem oddDrain (n : Nat) : run0 p (3+2*(n+2)) (oddPhase n) = some ⟨2,[false],rep Z (n+2)++[true,true]⟩ := by
  have h := sweepL p 2 [] [] U Z 2 (packetC .lf) (n+2) [false] [true,true]
  exact join0 (enterOdd n) (by simpa only [List.nil_append] using h)
private theorem begin (R : List Bool) : run0 p 7 ⟨2,[false],Z++Z++R⟩ = some (Q 0 (Z++false::R)) := by rfl
private theorem oddStage (n : Nat) : run0 p (3+2*(n+2)+7+loopCost .lf 1 n+2*(1+n)) (oddPhase n) = some (Q (n+1) [false,true,true]) := by
  have h1 := oddDrain n
  have e : rep Z (n+2)++[true,true] = Z++Z++(rep Z n++[true,true]) := by simp only [rep,List.append_assoc]
  rw [e] at h1
  have h2 := begin (rep Z n++[true,true])
  have h3 := loop .lf 1 n [true,true]
  have h4 := readPairs .lf 0 (1+n) [false,true,true]
  rw [show 1+n+0=n+1 by omega] at h4
  exact join0 (join0 (join0 h1 h2) h3) h4
private theorem terminal (n : Nat) : run0 p (2+2*(n+1)+4+2*(n+2)+2+7) (Q (n+1) [false,true,true]) = some (P (n+3)) := by
  have h1 := enterC .lf (n+1) [true]
  have h2 := drainOdd .lf (n+1) 1 [true]
  have h3 := finishC .lf (rep Z (n+1)++[true])
  have h4 := readPairs .lf 0 (n+2) [true]
  simp only [Nat.add_zero] at h4
  have h3' : run0 p 4 (C 1 (rep Z (n+1)++[true])) = some (Q 0 (rep Z (n+2)++[true])) := by
    simpa only [base,p,Nat.mul_zero,Nat.add_zero,Nat.zero_add,rep,List.append_assoc] using h3
  have raw : ∀ L : List Bool, run0 p 2 ⟨0,false::L,[true]⟩ = some ⟨0,[false,true,true]++L,[]⟩ := by intro L;rfl
  have h5 : run0 p 2 (Q (n+2) [true]) = some (Q (n+3) []) := by
    simpa only [Q,rep,U,List.cons_append,List.nil_append,List.append_assoc] using raw (rep U (n+2)++[false])
  have raw2 : ∀ L : List Bool, run0 p 7 ⟨0,false::L,[]⟩ = some ⟨0,[true,true,true,true]++L,[]⟩ := by intro L;rfl
  have h6 : run0 p 7 (Q (n+3) []) = some (P (n+3)) := by
    simpa only [Q,P,rep,U,List.cons_append,List.nil_append,List.append_assoc] using raw2 (rep U (n+3)++[false])
  exact join0 (join0 (join0 (join0 (join0 h1 h2) h3') h4) h5) h6

def phase (n : Nat) := P (3+3*n)
def epoch (n : Nat) := let k:=3+3*n; (3+2*k+4+2*(k+1)+2)+(3+2*(k+2)+7+loopCost .lf 1 k+2*(1+k))+(2+2*(k+1)+4+2*(k+2)+2+7)
theorem entry : run0 p 55 ⟨0,[],[]⟩ = some (phase 0) := by rfl
theorem growth (n : Nat) : run0 p (epoch n) (phase n) = some (phase (n+1)) := by
  have h := join0 (join0 (evenOdd (3+3*n)) (oddStage (3+3*n))) (terminal (3+3*n))
  simpa only [phase,epoch,show 3+3*n+3=3+3*(n+1) by omega] using h

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p phase 55 epoch entry
    (fun n => by simp only [epoch]; omega) growth m hm
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1REAlternate
