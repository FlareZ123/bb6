import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent24Raw45D2R1A1REMarker
open BB6Coverage BB6Coverage.Agent31Pump

inductive V where | ra | re

def table (v : V) : PartialMachine := fun s => match s with
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,true,4⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨true,true,0⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (2,true) => some (some ⟨false,false,5⟩)
  | (3,false) => some (some ⟨true,false,3⟩)
  | (3,true) => some (some ⟨true,true,1⟩)
  | (4,false) => some (some ⟨true,false,2⟩)
  | (5,false) => some (some ⟨false,true,(match v with | .re => 4 | _ => 0)⟩)
  | (5,true) => some (some ⟨false,false,0⟩)
  | _ => none

def base : V → Nat | .re => 1 | _ => 0
def entryTime : V → Nat | .ra => 35 | .re => 37
def U := [true,true]
def Z := [true,false]
def Q (n : Nat) (L R : List Bool) : Z0 := ⟨0,false::(rep U n++false::L),R⟩
def C (n : Nat) (L R : List Bool) : Z0 := ⟨2,true::(rep U n++false::L),R⟩
def P (n : Nat) (L : List Bool) : Z0 := ⟨0,rep U (n+3)++false::L,[]⟩
private theorem repAdd (P : List Bool) (m n : Nat) : rep P (m+n) = rep P m++rep P n := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [Nat.succ_add];simp only [rep,ih,List.append_assoc]
private theorem packetA (v : V) (L R : List Bool) :
    run0 (table v) 2 ⟨0,[false]++L,Z++R⟩ = some ⟨0,[false]++U++L,R⟩ := by cases v <;> rfl
private theorem readPairs (v : V) (k n : Nat) (L R : List Bool) :
    run0 (table v) (2*n) (Q k L (rep Z n++R)) = some (Q (n+k) L R) := by
  have h := sweepR (table v) 0 [false] [] Z U 2 (packetA v) n (rep U k++false::L) R
  simpa only [Q,repAdd,List.nil_append,List.cons_append,List.append_assoc] using h
private theorem packetC (v : V) (L R : List Bool) :
    run0 (table v) 4 ⟨2,[true]++U++L,R⟩ = some ⟨2,[true]++L,Z++R⟩ := by cases v <;> rfl
private theorem drainOdd (v : V) (k n : Nat) (L R : List Bool) :
    run0 (table v) (4*k) (C (k+n) L R) = some (C n L (rep Z k++R)) := by
  have h := sweepL (table v) 2 [true] [] U Z 4 (packetC v) k (rep U n++false::L) R
  simpa only [C,repAdd,List.nil_append,List.append_assoc,List.cons_append] using h
private theorem enterC (v : V) (k : Nat) (L R : List Bool) :
    run0 (table v) 2 (Q k L (false::true::R)) = some (C (k+1) L R) := by
  simp only [C,Q,rep,U,List.cons_append,List.nil_append];cases v <;> rfl
private theorem finishC (v : V) (L R : List Bool) :
    run0 (table v) (6+8*base v) (C (base v+1) L R) = some (Q (base v) L (Z++R)) := by cases v <;> rfl
private theorem shift (v : V) (k : Nat) (L R : List Bool) :
    run0 (table v) (6*k+8+8*base v)
      (Q (base v) L (rep Z k++(false::true::false::R))) = some (Q (base v) L (rep Z (k+1)++false::R)) := by
  have h1 := readPairs v (base v) k L (false::true::false::R)
  have h2 := enterC v (k+base v) L (false::R)
  have h3 := drainOdd v k (base v+1) L (false::R)
  have h4 := finishC v L (rep Z k++false::R)
  have h := join0 (join0 (join0 h1 h2) (by simpa only [show k+base v+1=k+(base v+1) by omega] using h3)) h4
  simpa only [rep,List.append_assoc,show 2*k+2+4*k+(6+8*base v)=6*k+8+8*base v by omega] using h

def loopCost (v : V) (k : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 6*k+8+8*base v+loopCost v (k+1) j
private theorem loop (v : V) (k j : Nat) (L R : List Bool) :
    run0 (table v) (loopCost v k j) (Q (base v) L (rep Z k++false::(rep Z j++R))) =
      some (Q (base v) L (rep Z (k+j)++false::R)) := by
  induction j generalizing k with
  | zero => simp only [loopCost,rep,List.nil_append,Nat.add_zero,run0]
  | succ j ih =>
    have h1 := shift v k L (rep Z j++R)
    have h2 := ih (k+1)
    have h := join0 h1 h2
    simpa only [loopCost,rep,Z,List.cons_append,List.nil_append,List.append_assoc,show k+1+j=k+(j+1) by omega] using h
private theorem enterDrain (v : V) (n : Nat) (L : List Bool) :
    run0 (table v) 2 (P n L) = some ⟨2,rep U (n+3)++false::L,[true]⟩ := by cases v <;> rfl
private theorem drainAll (v : V) (n : Nat) (L : List Bool) :
    run0 (table v) (2+4*(n+2)) (P n L) = some ⟨2,[true,true,false]++L,rep Z (n+2)++[true]⟩ := by
  have h := sweepL (table v) 2 [true] [] U Z 4 (packetC v) (n+2) (true::false::L) [true]
  have rot : ∀ k, [true]++rep U k++true::false::L=rep U (k+1)++false::L := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [rep,U,List.cons_append,List.nil_append] at ih ⊢;rw [ih]
  rw [rot (n+2)] at h
  simpa only [List.nil_append,List.cons_append] using join0 (enterDrain v n L) (by simpa only [List.nil_append,List.cons_append] using h)
private def beginCost (v : V) : Nat := 13+4*base v
private theorem begin (v : V) (L R : List Bool) :
    run0 (table v) (beginCost v) ⟨2,[true,true,false]++L,Z++Z++R⟩ = some (Q (base v) (U++L) (rep Z (1-base v)++false::R)) := by cases v <;> rfl
private theorem stage (v : V) (n : Nat) (L : List Bool) :
    run0 (table v) (2+4*(n+2)+beginCost v+loopCost v (1-base v) n+2*(1-base v+n)) (P n L) =
      some (Q (n+1) (U++L) [false,true]) := by
  have h1 := drainAll v n L
  have e : rep Z (n+2)++[true] = Z++Z++(rep Z n++[true]) := by simp only [rep,List.append_assoc]
  rw [e] at h1
  have h2 := begin v L (rep Z n++[true])
  have h3 := loop v (1-base v) n (U++L) [true]
  have h4 := readPairs v (base v) (1-base v+n) (U++L) [false,true]
  have e2 : 1-base v+n+base v=n+1 := by cases v <;> simp [base] <;> omega
  rw [e2] at h4
  exact join0 (join0 (join0 h1 h2) h3) h4
private theorem endOne (v : V) (n : Nat) (L : List Bool) :
    run0 (table v) (2+4*(n+1-base v)+(6+8*base v)+2*(n+2-base v)+7) (Q (n+1) L [false,true]) = some (P (n+1) L) := by
  have h1 := enterC v (n+1) L []
  have e : n+1+1=(n+1-base v)+(base v+1) := by cases v <;> simp [base] <;> omega
  rw [e] at h1
  have h2 := drainOdd v (n+1-base v) (base v+1) L []
  have h3 := finishC v L (rep Z (n+1-base v)++[])
  have h4 := readPairs v (base v) (n+2-base v) L []
  have e1 : Z++(rep Z (n+1-base v)++[]) = rep Z (n+2-base v)++[] := by
    have h : n+2-base v=(n+1-base v)+1 := by cases v <;> simp [base] <;> omega
    rw [h];simp only [rep,List.append_assoc]
  rw [e1] at h3
  have e2 : n+2-base v+base v=n+2 := by cases v <;> simp [base] <;> omega
  rw [e2] at h4
  have raw : ∀ L : List Bool, run0 (table v) 7 ⟨0,false::L,[]⟩ = some ⟨0,[true,true,true,true]++L,[]⟩ := by intro L;cases v <;> rfl
  have h5 : run0 (table v) 7 (Q (n+2) L []) = some (P (n+1) L) := by
    have e : n+1+3=(n+2)+2 := by omega
    simpa only [Q,P,e,rep,U,List.cons_append,List.nil_append,List.append_assoc] using raw (rep U (n+2)++false::L)
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) h5

def stepCost (v : V) (n : Nat) := 2+4*(n+2)+beginCost v+loopCost v (1-base v) n+2*(1-base v+n)+(2+4*(n+1-base v)+(6+8*base v)+2*(n+2-base v)+7)
def phase (n : Nat) := P n (rep U (n+1))
def epoch (v : V) (n : Nat) := stepCost v n
theorem entry (v : V) : run0 (table v) (entryTime v) ⟨0,[],[]⟩ = some (phase 0) := by cases v <;> rfl
theorem growth (v : V) (n : Nat) : run0 (table v) (epoch v n) (phase n) = some (phase (n+1)) := by
  exact join0 (stage v n (rep U (n+1))) (endOne v n (U++rep U (n+1)))

theorem never (v : V) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) phase (entryTime v) (epoch v) (entry v)
    (fun n => by simp only [epoch,stepCost]; omega) (growth v) m hm

#print axioms loop
#print axioms growth
#print axioms never
end BB6.Agent24Raw45D2R1A1REMarker
