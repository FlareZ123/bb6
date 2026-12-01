import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCOneRDCounter
open BB6Coverage BB6Coverage.Agent31Pump

def inc : List Bool → List Bool
  | [] => [true]
  | false::ds => true::ds
  | true::ds => false::inc ds

def carry : List Bool → Nat
  | true::ds => carry ds+1
  | _ => 0

def digitsAt (base : List Bool) : Nat → List Bool
  | 0 => base
  | n+1 => inc (digitsAt base n)

def dCfg (L ds : List Bool) : Z0 :=
  ⟨3,ds.headD false::true::L,ds.tail⟩

def commonTable (a1 : Move) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some a1)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨false,true,5⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | _,_ => none

def family (U base : List Bool) (k : Nat) : Z0 :=
  ⟨0,[false,true,false]++U,[false,false,false]++digitsAt base k⟩

theorem prelude (a1 : Move) (U ds : List Bool) :
    run0 (commonTable a1) 16 ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some (dCfg ([true,true,true,true,false]++U) ds) := by cases ds <;> rfl

theorem carryRun (a1 : Move) (L ds : List Bool) :
    run0 (commonTable a1) (2*carry ds+2) (dCfg L ds) =
      some ⟨4,L,false::inc ds⟩ := by
  induction ds generalizing L with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | false => rfl
    | true =>
      have h : run0 (commonTable a1) 1 (dCfg L (true::ds)) =
          some (dCfg (true::L) ds) := by cases ds <;> rfl
      have j : run0 (commonTable a1) 1 ⟨4,true::L,false::inc ds⟩ =
          some ⟨4,L,false::inc (true::ds)⟩ := by rfl
      have z := join0 (join0 h (ih (true::L))) j
      have hc : 1+(2*carry ds+2)+1=2*carry (true::ds)+2 := by simp only [carry]; omega
      rw [hc] at z
      exact z

theorem finish (a1 : Move) (U X : List Bool) :
    run0 (commonTable a1) 6 ⟨4,[true,true,true,true,false]++U,false::X⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++X⟩ := by rfl

theorem advance (a1 : Move) (U ds : List Bool) :
    run0 (commonTable a1) (24+2*carry ds)
      ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++inc ds⟩ := by
  have h := join0 (join0 (prelude a1 U ds) (carryRun a1 ([true,true,true,true,false]++U) ds)) (finish a1 U (inc ds))
  have hc : 16+(2*carry ds+2)+6=24+2*carry ds := by omega
  rw [hc] at h
  exact h

theorem commonNever (a1 : Move) (U base : List Bool) (entry : Nat)
    (h : run0 (commonTable a1) entry ⟨0,[],[]⟩ = some (family U base 0))
    (m : Machine) (hm : compatible (commonTable a1) m) : NeverHalts m :=
  never_of_growth (commonTable a1) (family U base) entry
    (fun k => 24+2*carry (digitsAt base k)) h (by intro k; omega)
    (fun k => advance a1 U (digitsAt base k)) m hm

namespace V0
def table := commonTable ⟨false,true,4⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  commonNever ⟨false,true,4⟩ [false,true,false,true,true,true,false] [true] 56 (by rfl) m hm
end V0

namespace V1
def table := commonTable ⟨true,true,4⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  commonNever ⟨true,true,4⟩ [true,true,false,true,true,true,false] [true] 56 (by rfl) m hm
end V1

namespace V2
def table := commonTable ⟨false,true,5⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  commonNever ⟨false,true,5⟩ [true,false,true,true,true,false] [true] 55 (by rfl) m hm
end V2

namespace V3
def table := commonTable ⟨true,true,5⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  commonNever ⟨true,true,5⟩ [true,true,true,false] [false,false,true] 61 (by rfl) m hm
end V3

namespace Alt
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,4⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,3⟩)
  | 4,false => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,true,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,1⟩)
  | _,_ => none

def family (U base : List Bool) (k : Nat) : Z0 :=
  ⟨0,[false,true,true,false]++U,[false,false,false]++digitsAt base k⟩

theorem prelude (U ds : List Bool) :
    run0 table 18 ⟨0,[false,true,true,false]++U,[false,false,false]++ds⟩ =
      some (dCfg ([true,true,true,true,true,false]++U) ds) := by cases ds <;> rfl

theorem carryRun (L ds : List Bool) :
    run0 table (4*carry ds+2) (dCfg L ds) =
      some ⟨4,L,true::inc ds⟩ := by
  induction ds generalizing L with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | false => rfl
    | true =>
      have h : run0 table 1 (dCfg L (true::ds)) =
          some (dCfg (true::L) ds) := by cases ds <;> rfl
      have j : run0 table 3 ⟨4,true::L,true::inc ds⟩ =
          some ⟨4,L,true::inc (true::ds)⟩ := by rfl
      have z := join0 (join0 h (ih (true::L))) j
      have hc : 1+(4*carry ds+2)+3=4*carry (true::ds)+2 := by simp only [carry]; omega
      rw [hc] at z
      exact z

theorem finish (U X : List Bool) :
    run0 table 18 ⟨4,[true,true,true,true,true,false]++U,true::X⟩ =
      some ⟨0,[false,true,true,false]++U,[false,false,false]++X⟩ := by rfl

theorem advance (U ds : List Bool) :
    run0 table (38+4*carry ds)
      ⟨0,[false,true,true,false]++U,[false,false,false]++ds⟩ =
      some ⟨0,[false,true,true,false]++U,[false,false,false]++inc ds⟩ := by
  have h := join0 (join0 (prelude U ds) (carryRun ([true,true,true,true,true,false]++U) ds)) (finish U (inc ds))
  have hc : 18+(4*carry ds+2)+18=38+4*carry ds := by omega
  rw [hc] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (family [true,true,true,true,false] [true]) 109
    (fun k => 38+4*carry (digitsAt [true] k)) (by rfl) (by intro k; omega)
    (fun k => advance [true,true,true,true,false] (digitsAt [true] k)) m hm
end Alt

#print axioms V0.never
#print axioms V1.never
#print axioms V2.never
#print axioms V3.never
#print axioms Alt.never
end BB6.Agent32Raw30OneLCOneRDCounter
