import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0RB147
open BB6Coverage BB6Coverage.Agent31Pump

def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some (if v then ⟨true,true,1⟩ else ⟨false,false,1⟩))
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨true,false,5⟩)
  | 5,true => some (some ⟨false,false,0⟩)
  | _,_ => none

abbrev U (n : Nat) := List.replicate n true
def P : List Bool := [true,false,false]
def S : List Bool := [true,false,true,true,true]
def startCost (v : Bool) := if v then 4 else 6
def rightCost (v : Bool) := if v then 8 else 10
def finishCost (v : Bool) := if v then 6 else 10
def entryCost (v : Bool) := if v then 12 else 14

theorem leftStep (v : Bool) (L R : List Bool) :
    run0 (table v) 3 ⟨5,U 3++L,R⟩ = some ⟨5,L,P++R⟩ := by cases v <;> rfl

theorem start1 (v : Bool) (R : List Bool) :
    run0 (table v) (startCost v) ⟨5,[true],P++R⟩ = some ⟨1,[false]++U 3,[false]++R⟩ := by cases v <;> rfl

theorem right1 (v : Bool) (L R : List Bool) :
    run0 (table v) (rightCost v) ⟨1,[false]++L,[false]++(P++P)++R⟩ =
      some ⟨1,[false]++U 6++L,[false]++R⟩ := by cases v <;> rfl

theorem end1 (v : Bool) (L : List Bool) :
    run0 (table v) 13 ⟨1,[false]++L,[false,true]⟩ = some ⟨5,U 2++L,S⟩ := by cases v <;> rfl

theorem start2 (v : Bool) (R : List Bool) :
    run0 (table v) 9 ⟨5,U 2,P++R⟩ = some ⟨1,[false]++U 5,R⟩ := by cases v <;> rfl

theorem right2 (v : Bool) (L R : List Bool) :
    run0 (table v) (rightCost v) ⟨1,[false]++L,(P++P)++R⟩ =
      some ⟨1,[false]++U 6++L,R⟩ := by cases v <;> rfl

theorem end2 (v : Bool) (L : List Bool) :
    run0 (table v) (finishCost v) ⟨1,[false]++L,S⟩ = some ⟨5,U 5++L,[true]⟩ := by cases v <;> rfl

def C (k : Nat) : Z0 := ⟨5,U (6*k+4),[true]⟩
def D (k : Nat) : Z0 := ⟨5,U (6*k+5),S⟩
theorem entry (v : Bool) : run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (C 0) := by cases v <;> rfl

theorem repU (a n : Nat) : rep (U a) n = U (a*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,Nat.mul_succ,Nat.add_comm (a*n) a,List.replicate_append_replicate]

theorem repDouble (W : List Bool) (k : Nat) : rep (W++W) k = rep W (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega,rep,rep,List.append_assoc]

def cost1 (v : Bool) (k : Nat) := 3*(2*k+1)+startCost v+rightCost v*k+13
def cost2 (v : Bool) (k : Nat) := 3*(2*k+1)+9+rightCost v*k+finishCost v

theorem phase1 (v : Bool) (k : Nat) : run0 (table v) (cost1 v k) (C k) = some (D k) := by
  have h1 := sweepL (table v) 5 [] [] (U 3) P 3 (leftStep v) (2*k+1) [true] [true]
  simp only [List.nil_append,repU] at h1
  change run0 (table v) _ ⟨5,U (3*(2*k+1))++U 1,[true]⟩ = _ at h1
  rw [List.replicate_append_replicate,show 3*(2*k+1)+1=6*k+4 by omega] at h1
  simp only [rep,List.append_assoc] at h1
  have h2 := start1 v (rep P (2*k)++[true])
  have h3 := sweepR (table v) 1 [false] [false] (P++P) (U 6) (rightCost v) (right1 v) k (U 3) [true]
  simp only [repDouble,repU,List.replicate_append_replicate,List.append_assoc] at h3
  have h4 := end1 v (U (6*k+3))
  simp only [List.replicate_append_replicate,show 2+(6*k+3)=6*k+5 by omega] at h4
  exact join0 (join0 (join0 h1 h2) h3) h4

theorem phase2 (v : Bool) (k : Nat) : run0 (table v) (cost2 v k) (D k) = some (C (k+1)) := by
  have h1 := sweepL (table v) 5 [] [] (U 3) P 3 (leftStep v) (2*k+1) (U 2) S
  simp only [List.nil_append,repU,List.replicate_append_replicate,show 3*(2*k+1)+2=6*k+5 by omega] at h1
  simp only [rep,List.append_assoc] at h1
  have h2 := start2 v (rep P (2*k)++S)
  have h3 := sweepR (table v) 1 [false] [] (P++P) (U 6) (rightCost v) (right2 v) k (U 5) S
  simp only [List.nil_append,repDouble,repU,List.replicate_append_replicate,List.append_assoc] at h3
  have h4 := end2 v (U (6*k+5))
  simp only [List.replicate_append_replicate,show 5+(6*k+5)=6*(k+1)+4 by omega] at h4
  exact join0 (join0 (join0 h1 h2) h3) h4

def cost (v : Bool) (k : Nat) := cost1 v k + cost2 v k
theorem growth (v : Bool) (k : Nat) : run0 (table v) (cost v k) (C k) = some (C (k+1)) := join0 (phase1 v k) (phase2 v k)

theorem neverVariant (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) C (entryCost v) (cost v) (entry v)
    (fun k => by unfold cost cost1 cost2; omega) (growth v) m hm

namespace M147
def table := E0RB147.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := neverVariant false m hm
#print axioms never
end M147
namespace M2077
def table := E0RB147.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := neverVariant true m hm
#print axioms never
end M2077
end BB6.Agent19Raw40.E0RB147
