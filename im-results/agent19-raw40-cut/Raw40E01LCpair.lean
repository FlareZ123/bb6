import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent19Raw40.E01LCpair
open BB6Coverage BB6Coverage.Agent31Pump

def machine (b : Bool) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,4⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,3⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,false,2⟩)
  | 4,true => some (some ⟨b,false,5⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none

def P (b : Bool) : List Bool := [true,true,true,b,false]
def I : List Bool := [true,true,true,true,true]
def T : List Bool := [true,true,true]
def W : List Bool := [true,true,true,true,true,true,true]
def q (b : Bool) : Fin 6 := if b then 1 else 2
def fam (b : Bool) (n : Nat) : Z0 := ⟨4,[],false::(rep (P b) (n+1)++T)⟩

theorem initial (b : Bool) : run0 (machine b) 31 ⟨0,[],[]⟩ = some (fam b 0) := by cases b <;> rfl
theorem beginSweep (b : Bool) (R : List Bool) :
    run0 (machine b) 12 ⟨4,[],false::(P b++R)⟩ = some ⟨q b,false::W,R⟩ := by cases b <;> cases R <;> rfl

theorem scanOne (b : Bool) (L R : List Bool) :
    run0 (machine b) 7 ⟨q b,[false]++L,P b++R⟩ = some ⟨q b,[false]++I++L,R⟩ := by cases b <;> cases R <;> rfl

theorem scanEnd (b : Bool) (L : List Bool) :
    run0 (machine b) 11 ⟨q b,[false]++L,T⟩ = some ⟨0,[true,true,true,true]++L,T⟩ := by cases b <;> cases L <;> rfl

theorem leftOne (b : Bool) (L R : List Bool) :
    run0 (machine b) 7 ⟨0,[true]++I++L,R⟩ = some ⟨0,[true]++L,P b++R⟩ := by cases b <;> rfl

theorem lastStep (b : Bool) (R : List Bool) :
    run0 (machine b) 1 ⟨0,[true],R⟩ = some ⟨4,[],false::R⟩ := by rfl

theorem glue (n : Nat) : [true,true,true,true]++(rep I n++W) = [true]++rep I (n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change I ++ ([true,true,true,true]++(rep I n++W)) = I ++ ([true]++rep I (n+2))
    rw [ih]

theorem growth (b : Bool) (n : Nat) : run0 (machine b) (38+14*n) (fam b n) = some (fam b (n+1)) := by
  have h1 := beginSweep b (rep (P b) n++T)
  have h2 := sweepR (machine b) (q b) [false] [] (P b) I 7 (scanOne b) n W T
  simp only [List.nil_append] at h2
  have h3 := scanEnd b (rep I n++W)
  have h4 := join0 (join0 h1 h2) h3
  have h5 := sweepL (machine b) 0 [true] [] I (P b) 7 (leftOne b) (n+2) [] T
  simp only [List.nil_append,List.append_nil] at h5
  rw [glue n] at h4
  have h6 := join0 (join0 h4 h5) (lastStep b (rep (P b) (n+2)++T))
  rw [show 38+14*n = 12+7*n+11+7*(n+2)+1 by omega]
  exact h6

namespace M1779
def table := machine false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := never_of_growth table (fam false) 31 (fun n => 38+14*n) (initial false) (by intro; omega) (growth false) m hm
#print axioms never
end M1779
namespace M1789
def table := machine true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := never_of_growth table (fam true) 31 (fun n => 38+14*n) (initial true) (by intro; omega) (growth true) m hm
#print axioms never
end M1789
end BB6.Agent19Raw40.E01LCpair
