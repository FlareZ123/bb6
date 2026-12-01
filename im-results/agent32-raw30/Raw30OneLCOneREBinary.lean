import SweepPumping
import Raw30OneLCOneRDCounter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLCOneREBinary
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent32Raw30OneLCOneRDCounter (inc carry digitsAt)

def family (U base : List Bool) (k : Nat) : Z0 :=
  ⟨0,[false,true,false]++U,[false,false,false]++digitsAt base k⟩

namespace ECarry
def table (v : Move) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some v)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,5⟩)
  | 4,true => some (some ⟨false,true,4⟩)
  | 5,false => some (some ⟨false,false,5⟩)
  | 5,true => some (some ⟨true,true,0⟩)
  | _,_ => none

def cCfg (L ds : List Bool) : Z0 :=
  ⟨4,ds.headD false::L,ds.tail⟩

theorem prelude (v : Move) (U ds : List Bool) :
    run0 (table v) 16 ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some (cCfg ([false,false,false,false,true,false]++U) ds) := by cases ds <;> rfl

theorem carryRun (v : Move) (L ds : List Bool) :
    run0 (table v) (2*carry ds+1) (cCfg L ds) =
      some ⟨5,L,inc ds⟩ := by
  induction ds generalizing L with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | false => rfl
    | true =>
      have h : run0 (table v) 1 (cCfg L (true::ds)) =
          some (cCfg (false::L) ds) := by cases ds <;> rfl
      have j : run0 (table v) 1 ⟨5,false::L,inc ds⟩ =
          some ⟨5,L,inc (true::ds)⟩ := by rfl
      have z := join0 (join0 h (ih (false::L))) j
      have hc : 1+(2*carry ds+1)+1=2*carry (true::ds)+1 := by simp only [carry]; omega
      rw [hc] at z
      exact z

theorem finish (v : Move) (U X : List Bool) :
    run0 (table v) 5 ⟨5,[false,false,false,false,true,false]++U,X⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++X⟩ := by rfl

theorem advance (v : Move) (U ds : List Bool) :
    run0 (table v) (22+2*carry ds)
      ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++inc ds⟩ := by
  have h := join0 (join0 (prelude v U ds) (carryRun v ([false,false,false,false,true,false]++U) ds)) (finish v U (inc ds))
  have hc : 16+(2*carry ds+1)+5=22+2*carry ds := by omega
  rw [hc] at h
  exact h

theorem commonNever (v : Move) (U base : List Bool) (entry : Nat)
    (h : run0 (table v) entry ⟨0,[],[]⟩ = some (family U base 0))
    (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (family U base) entry
    (fun k => 22+2*carry (digitsAt base k)) h (by intro k; omega)
    (fun k => advance v U (digitsAt base k)) m hm
end ECarry

namespace FCarry
def table (v : Move) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,0⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some v)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,true,5⟩)
  | _,_ => none

def cCfg (L ds : List Bool) : Z0 :=
  ⟨5,ds.headD false::L,ds.tail⟩

theorem prelude (v : Move) (U ds : List Bool) :
    run0 (table v) 16 ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some (cCfg ([true,true,true,false,true,false]++U) ds) := by cases ds <;> rfl

theorem carryRun (v : Move) (L ds : List Bool) :
    run0 (table v) (2*carry ds+1) (cCfg L ds) =
      some ⟨0,L,inc ds⟩ := by
  induction ds generalizing L with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | false => rfl
    | true =>
      have h : run0 (table v) 1 (cCfg L (true::ds)) =
          some (cCfg (true::L) ds) := by cases ds <;> rfl
      have j : run0 (table v) 1 ⟨0,true::L,inc ds⟩ =
          some ⟨0,L,inc (true::ds)⟩ := by rfl
      have z := join0 (join0 h (ih (true::L))) j
      have hc : 1+(2*carry ds+1)+1=2*carry (true::ds)+1 := by simp only [carry]; omega
      rw [hc] at z
      exact z

theorem finish (v : Move) (U X : List Bool) :
    run0 (table v) 3 ⟨0,[true,true,true,false,true,false]++U,X⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++X⟩ := by rfl

theorem advance (v : Move) (U ds : List Bool) :
    run0 (table v) (20+2*carry ds)
      ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++inc ds⟩ := by
  have h := join0 (join0 (prelude v U ds) (carryRun v ([true,true,true,false,true,false]++U) ds)) (finish v U (inc ds))
  have hc : 16+(2*carry ds+1)+3=20+2*carry ds := by omega
  rw [hc] at h
  exact h

theorem commonNever (v : Move) (U base : List Bool) (entry : Nat)
    (h : run0 (table v) entry ⟨0,[],[]⟩ = some (family U base 0))
    (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (family U base) entry
    (fun k => 20+2*carry (digitsAt base k)) h (by intro k; omega)
    (fun k => advance v U (digitsAt base k)) m hm
end FCarry

namespace AltCarry
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨false,false,4⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def cCfg (L ds : List Bool) : Z0 :=
  ⟨5,ds.headD false::L,ds.tail⟩

theorem prelude (U ds : List Bool) :
    run0 table 18 ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some (cCfg ([false,false,false,false,true,false]++U) ds) := by cases ds <;> rfl

theorem carryRun (L ds : List Bool) :
    run0 table (2*carry ds+1) (cCfg L ds) =
      some ⟨4,L,inc ds⟩ := by
  induction ds generalizing L with
  | nil => rfl
  | cons b ds ih =>
    cases b with
    | false => rfl
    | true =>
      have h : run0 table 1 (cCfg L (true::ds)) =
          some (cCfg (false::L) ds) := by cases ds <;> rfl
      have j : run0 table 1 ⟨4,false::L,inc ds⟩ =
          some ⟨4,L,inc (true::ds)⟩ := by rfl
      have z := join0 (join0 h (ih (false::L))) j
      have hc : 1+(2*carry ds+1)+1=2*carry (true::ds)+1 := by simp only [carry]; omega
      rw [hc] at z
      exact z

theorem finish (U X : List Bool) :
    run0 table 5 ⟨4,[false,false,false,false,true,false]++U,X⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++X⟩ := by rfl

theorem advance (U ds : List Bool) :
    run0 table (24+2*carry ds)
      ⟨0,[false,true,false]++U,[false,false,false]++ds⟩ =
      some ⟨0,[false,true,false]++U,[false,false,false]++inc ds⟩ := by
  have h := join0 (join0 (prelude U ds) (carryRun ([false,false,false,false,true,false]++U) ds)) (finish U (inc ds))
  have hc : 18+(2*carry ds+1)+5=24+2*carry ds := by omega
  rw [hc] at h
  exact h

theorem commonNever (U base : List Bool) (entry : Nat)
    (h : run0 table entry ⟨0,[],[]⟩ = some (family U base 0))
    (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (family U base) entry
    (fun k => 24+2*carry (digitsAt base k)) h (by intro k; omega)
    (fun k => advance U (digitsAt base k)) m hm
end AltCarry

namespace M12
def table := AltCarry.table
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  AltCarry.commonNever [true,true,true,false] [true] 51 (by rfl) m hm
#print axioms never
end M12

namespace M37
def table := ECarry.table ⟨true,true,0⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  ECarry.commonNever ⟨true,true,0⟩ [true,true,true,false] [false,true] 51 (by rfl) m hm
#print axioms never
end M37

namespace M38
def table := ECarry.table ⟨true,true,1⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  ECarry.commonNever ⟨true,true,1⟩ [true,true,true,false] [true] 47 (by rfl) m hm
#print axioms never
end M38

namespace M39
def table := ECarry.table ⟨false,false,5⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  ECarry.commonNever ⟨false,false,5⟩ [true,true,true,false] [true] 49 (by rfl) m hm
#print axioms never
end M39

namespace M40
def table := ECarry.table ⟨false,true,5⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  ECarry.commonNever ⟨false,true,5⟩ [true,true,true,false] [true] 51 (by rfl) m hm
#print axioms never
end M40

namespace M41
def table := ECarry.table ⟨true,true,5⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  ECarry.commonNever ⟨true,true,5⟩ [true,true,true,false] [false,true] 53 (by rfl) m hm
#print axioms never
end M41

namespace M48
def table := FCarry.table ⟨true,true,0⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  FCarry.commonNever ⟨true,true,0⟩ [true,true,true,false] [false,true] 45 (by rfl) m hm
#print axioms never
end M48

namespace M49
def table := FCarry.table ⟨true,true,1⟩
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  FCarry.commonNever ⟨true,true,1⟩ [true,true,true,false] [true] 41 (by rfl) m hm
#print axioms never
end M49

end BB6.Agent32Raw30OneLCOneREBinary
