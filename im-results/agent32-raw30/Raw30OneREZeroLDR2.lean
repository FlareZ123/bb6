import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLDR2
open BB6Coverage BB6Coverage.Agent31Pump

def tab : PartialMachine := fun (q,b) =>
  match q.val,b with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => none
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨true,false,5⟩)
  | 4,false => some (some ⟨false,false,3⟩)
  | 4,true => some (some ⟨false,true,1⟩)
  | 5,false => some (some ⟨false,false,0⟩)
  | 5,true => some (some ⟨false,true,2⟩)
  | _,_ => none
def table : PartialMachine := tab

def P : List Bool := [true,true,false]
def W (n : Nat) : List Bool := rep P n ++ [true,false]
def B0 (L R : List Bool) : Z0 := ⟨1,false::L,R⟩
def A (L R : List Bool) : Z0 := ⟨0,L,R⟩
def Sec (n : Nat) : Z0 := ⟨1,[],W n⟩
def cost : Nat → Nat
  | 0 => 9
  | n+1 => 4*cost n+13

theorem ws (n : Nat) : W (n+1) = P ++ W n := by simp only [W,rep,List.append_assoc]
theorem cost_pos (n : Nat) : 0<cost n := by cases n <;> simp [cost]

theorem enter (L R : List Bool) :
  run0 tab 3 (B0 L (P++R)) = some (B0 ([false,true,true]++L) R) := rfl
theorem a0 (L R : List Bool) :
  run0 tab 1 (A (false::L) (false::R)) = some (B0 (true::L) R) := rfl
theorem middle (L R : List Bool) :
  run0 tab 5 (A ([true,true,true]++L) (false::R)) =
    some (B0 ([false,true,false]++L) R) := rfl
theorem exitBlock (L R : List Bool) :
  run0 tab 3 (A ([true,true,false]++L) (false::R)) =
    some (A L (false::(P++R))) := rfl

-- All n, arbitrary left context, fixed explicit zero padding on right.
-- Four inductive calls, not a bounded checked sequence of n values.
theorem descend (n : Nat) (L : List Bool) :
  run0 tab (cost n) (B0 L (W n)) = some (A L (false::W n)) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 := enter L (W n)
    have h2 := ih ([false,true,true]++L)
    have h3 := a0 ([true,true]++L) (W n)
    have h4 := ih ([true,true,true]++L)
    have h5 := middle L (W n)
    have h6 := ih ([false,true,false]++L)
    have h7 := a0 ([true,false]++L) (W n)
    have h8 := ih ([true,true,false]++L)
    have h9 := exitBlock L (W n)
    have H := join0 (join0 (join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6) h7) h8) h9
    rw [ws,cost]
    simpa only [show 3+cost n+1+cost n+5+cost n+1+cost n+3=4*cost n+13 by omega] using H

theorem blankEntry (n : Nat) :
  run0 tab (cost n) (Sec n) = some (A [] (false::W n)) := by
  have H := descend n []
  have hp := cost_pos n
  generalize he : cost n = k at H hp ⊢
  cases k with
  | zero => omega
  | succ k => exact H

theorem leftBounce (R : List Bool) :
  run0 tab 1 (A [] (false::R)) = some (B0 [true] R) := rfl
theorem leftFinish (R : List Bool) :
  run0 tab 2 (A [true] (false::R)) = some ⟨1,[],P++R⟩ := rfl

theorem growth (n : Nat) :
  run0 tab (2*cost n+3) (Sec n) = some (Sec (n+1)) := by
  have H := join0 (join0 (join0 (blankEntry n) (leftBounce (W n))) (descend n [true])) (leftFinish (W n))
  simp only [Sec,ws]
  simpa only [show cost n+1+cost n+2=2*cost n+3 by omega,Sec] using H

theorem seed : run0 tab 68 ⟨0,[],[]⟩ = some (Sec 2) := rfl

-- Exact integer recurrence for the primitive transition cost of this section.
theorem cost_formula (n : Nat) : 3*cost n+13=40*4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cost,Nat.pow_succ]
    omega

theorem never (m : Machine) (hm : compatible tab m) : NeverHalts m :=
  never_of_growth tab (fun n => Sec (n+2)) 68 (fun n => 2*cost (n+2)+3)
    seed (by intro k; omega) (by intro k; simpa only [show k+2+1=(k+1)+2 by omega] using growth (k+2)) m hm

#print axioms growth
#print axioms seed
#print axioms cost_formula
#print axioms never
end BB6.Agent32Raw30OneREZeroLDR2
