import SweepPumping
import Raw30OneLCOneRDCounter
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30OneLCZeroREBinary
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent32Raw30OneLCOneRDCounter (inc carry digitsAt)

def commonTable (a1 : Move) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some a1)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨true,true,4⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,5⟩)
  | _,_ => none

def family (U base : List Bool) (k : Nat) : Z0 :=
  ⟨0,[false,true,false]++U,[false,false,false]++digitsAt base k⟩

def eCfg (L ds : List Bool) : Z0 := ⟨4,ds.headD false::L,ds.tail⟩

theorem prelude (a1 : Move) (U ds : List Bool) :
    run0 (commonTable a1) 16 ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some (eCfg ([true,true,true,true,false,false]++U) ds) := by cases ds <;> rfl

theorem carryRun (a1 : Move) (L ds : List Bool) :
    run0 (commonTable a1) (2*carry ds+1) (eCfg L ds) =
      some ⟨5,L,inc ds⟩ := by
  induction ds generalizing L with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | false => rfl
    | true =>
      have h : run0 (commonTable a1) 1 (eCfg L (true::ds)) =
          some (eCfg (true::L) ds) := by cases ds <;> rfl
      have j : run0 (commonTable a1) 1 ⟨5,true::L,inc ds⟩ =
          some ⟨5,L,inc (true::ds)⟩ := by rfl
      have z := join0 (join0 h (ih (true::L))) j
      have hc : 1+(2*carry ds+1)+1=2*carry (true::ds)+1 := by simp only [carry]; omega
      rw [hc] at z
      exact z

theorem finish (a1 : Move) (U X : List Bool) :
    run0 (commonTable a1) 5 ⟨5,[true,true,true,true,false,false]++U,X⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++X⟩ := by rfl

theorem advance (a1 : Move) (U ds : List Bool) :
    run0 (commonTable a1) (22+2*carry ds)
      ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++inc ds⟩ := by
  have h := join0 (join0 (prelude a1 U ds) (carryRun a1 ([true,true,true,true,false,false]++U) ds)) (finish a1 U (inc ds))
  have hc : 16+(2*carry ds+1)+5=22+2*carry ds := by omega
  rw [hc] at h
  exact h

theorem commonNever (a1 : Move) (U base : List Bool) (entry : Nat)
    (h : run0 (commonTable a1) entry ⟨0,[],[]⟩ = some (family U base 0))
    (m : Machine) (hm : compatible (commonTable a1) m) : NeverHalts m :=
  never_of_growth (commonTable a1) (family U base) entry
    (fun k => 22+2*carry (digitsAt base k)) h (by intro k; omega)
    (fun k => advance a1 U (digitsAt base k)) m hm

namespace V0
def table := commonTable ⟨true,true,0⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  commonNever ⟨true,true,0⟩ [true,true,true,false] [false,true] 51 (by rfl) m hm
end V0
namespace V1
def table := commonTable ⟨true,true,1⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  commonNever ⟨true,true,1⟩ [true,true,true,false] [true] 47 (by rfl) m hm
end V1
namespace V2
def table := commonTable ⟨false,true,5⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  commonNever ⟨false,true,5⟩ [true,false,true,true,true,false] [true] 49 (by rfl) m hm
end V2
namespace V3
def table := commonTable ⟨true,true,5⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  commonNever ⟨true,true,5⟩ [true,true,true,false] [false,false,true] 55 (by rfl) m hm
end V3

#print axioms commonNever
end BB6.Agent32Raw30OneLCZeroREBinary
