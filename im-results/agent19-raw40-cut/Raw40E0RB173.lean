import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E0RB173
open BB6Coverage BB6Coverage.Agent31Pump

def table (v : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some (if v then ⟨true,true,3⟩ else ⟨false,false,4⟩))
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨false,true,3⟩)
  | 5,true => some (some ⟨true,true,4⟩)
  | _,_ => none

def P : List Bool := [true,false,true]
def Q : List Bool := [true,true,true]
def sweepCost (v : Bool) := if v then 16 else 14
def finishCost (v : Bool) := if v then 11 else 9
def entryCost (v : Bool) := if v then 18 else 16

theorem rightStep (v : Bool) (L R : List Bool) :
    run0 (table v) 5 ⟨5,P++L,Q++R⟩ = some ⟨5,P++P++L,R⟩ := by cases v <;> rfl

theorem turn (v : Bool) (L : List Bool) :
    run0 (table v) 8 ⟨5,true::L,[]⟩ = some ⟨4,true::L,false::Q⟩ := by cases v <;> rfl

theorem leftStep (v : Bool) (L R : List Bool) :
    run0 (table v) (sweepCost v) ⟨4,(P++P)++L,[false]++R⟩ =
      some ⟨4,L,[false]++(Q++Q)++R⟩ := by cases v <;> rfl

theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) (finishCost v) ⟨4,[],false::Q++R⟩ = some ⟨5,P,Q++R⟩ := by cases v <;> rfl

def C (k : Nat) : Z0 := ⟨5,P,rep Q (2*k+1)⟩
theorem entry (v : Bool) : run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (C 0) := by cases v <;> rfl

theorem repDouble (W : List Bool) (k : Nat) : rep (W++W) k = rep W (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep,ih,show 2*(k+1)=2*k+2 by omega,rep,rep,List.append_assoc]

def cost (v : Bool) (k : Nat) := 5*(2*k+1)+8+sweepCost v*(k+1)+finishCost v

theorem growth (v : Bool) (k : Nat) : run0 (table v) (cost v k) (C k) = some (C (k+1)) := by
  have h1 := sweepR (table v) 5 P [] Q P 5 (rightStep v) (2*k+1) [] []
  simp only [List.nil_append,List.append_nil] at h1
  have h2 := turn v (false::true::rep P (2*k+1))
  change run0 (table v) 8 ⟨5,P++rep P (2*k+1),[]⟩ = some ⟨4,P++rep P (2*k+1),[false]++Q⟩ at h2
  have h3 := sweepL (table v) 4 [] [false] (P++P) (Q++Q) (sweepCost v) (leftStep v) (k+1) [] Q
  simp only [List.nil_append,List.append_nil,repDouble] at h3
  rw [show 2*(k+1)=(2*k+1)+1 by omega,rep] at h3
  rw [show 2*k+1+1=2*(k+1) by omega,List.append_assoc,rep_snoc] at h3
  have h4 := finish v (rep Q (2*(k+1)))
  exact join0 (join0 (join0 h1 h2) h3) h4

theorem neverVariant (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) C (entryCost v) (cost v) (entry v)
    (fun k => by unfold cost; omega) (growth v) m hm

namespace M173
def table := E0RB173.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := neverVariant false m hm
#print axioms never
end M173
namespace M2391
def table := E0RB173.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := neverVariant true m hm
#print axioms never
end M2391
end BB6.Agent19Raw40.E0RB173
