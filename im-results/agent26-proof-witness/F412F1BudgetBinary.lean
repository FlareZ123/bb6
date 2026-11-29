import F412Partition
import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1BudgetBinary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump

/-! The literal F1=1RE leaf with B1=0LF, E1=1RE and F0=0RA.
Right-hand least-significant-first digits 0000 and 1100 terminate in 110.
A carried one becomes a temporary 1111 block on the left. -/
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,4⟩) (1,true) (some ⟨false,false,5⟩)) (4,true) (some ⟨true,true,4⟩)) (5,false) (some ⟨false,true,0⟩)
def O : List Bool := [true,true,true,true]
def Z : List Bool := [false,false,false,false]
def encode : List Bool → List Bool
  | [] => [true,true,false]
  | b::bs => b :: b :: false :: false :: encode bs

def zeros : Nat → List Bool → List Bool
  | 0,bs => bs
  | n+1,bs => false :: zeros n bs

def next : List Bool → List Bool
  | [] => [false]
  | false::bs => true::bs
  | true::bs => false::next bs

def left (j : Nat) : List Bool := [false,true,true] ++ rep O j ++ [false,true,true,true,false]
def A (j : Nat) (bs : List Bool) : Z0 := ⟨2,left j,encode bs⟩
def E (j : Nat) : Z0 := ⟨2,left j,[]⟩

theorem encode_zeros (j : Nat) (bs : List Bool) : encode (zeros j bs) = rep Z j ++ encode bs := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [zeros,encode,rep,ih,Z,List.append_assoc,List.cons_append,List.nil_append]

theorem zeros_succ (j : Nat) (bs : List Bool) : zeros (j+1) bs = zeros j (false::bs) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change false :: zeros (j+1) bs = false :: zeros j (false::bs)
    rw [ih]

theorem carry (j : Nat) (bs : List Bool) :
    run0 p 4 (A j (true::bs)) = some (A (j+1) bs) := by rfl

theorem end_step (j : Nat) : run0 p 4 (A j []) = some (E (j+1)) := by rfl

theorem zero_begin (j : Nat) (Y : List Bool) :
    run0 p 10 ⟨2,left j,[false,false,false,false] ++ Y⟩ =
    some ⟨2,[true,true,true] ++ rep O j ++ [false,true,true,true,false],[true,true,false,false] ++ Y⟩ := by rfl

theorem overflow_begin (j : Nat) :
    run0 p 10 (E j) =
    some ⟨2,[true,true,true] ++ rep O j ++ [false,true,true,true,false],[true,true,false]⟩ := by rfl

theorem middle (j : Nat) (Y : List Bool) :
    run0 p (20*j) ⟨2,[true,true,true] ++ rep O j ++ [false,true,true,true,false],Y⟩ =
    some ⟨2,[true,true,true,false,true,true,true,false],rep Z j ++ Y⟩ := by
  have h := sweepL p 2 [true,true,true] [] O Z 20
    (by intro l r; rfl) j [false,true,true,true,false] Y
  simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h

theorem finish (Y : List Bool) :
    run0 p 8 ⟨2,[true,true,true,false,true,true,true,false],Y⟩ =
    some ⟨2,left 0,Y⟩ := by rfl

theorem zero_step (j : Nat) (bs : List Bool) :
    run0 p (20*j+18) (A j (false::bs)) = some (A 0 (zeros j (true::bs))) := by
  have h := join0 (join0 (zero_begin j (encode bs)) (middle j ([true,true,false,false] ++ encode bs)))
    (finish (rep Z j ++ ([true,true,false,false] ++ encode bs)))
  rw [show 20*j+18=10+20*j+8 by omega]
  simpa only [A,encode,encode_zeros,List.append_assoc,List.cons_append,List.nil_append] using h

theorem overflow (j : Nat) :
    run0 p (20*j+18) (E j) = some (A 0 (zeros j [])) := by
  have h := join0 (join0 (overflow_begin j) (middle j [true,true,false]))
    (finish (rep Z j ++ [true,true,false]))
  rw [show 20*j+18=10+20*j+8 by omega]
  simpa only [A,encode_zeros,encode] using h

def count (j : Nat) : List Bool → Nat
  | [] => 4 + (20*(j+1)+18)
  | false::bs => 20*j+18
  | true::bs => 4 + count (j+1) bs

theorem count_pos (j : Nat) (bs : List Bool) : 0 < count j bs := by
  cases bs with
  | nil => simp only [count]; omega
  | cons b bs => cases b <;> simp only [count] <;> omega

theorem increment (j : Nat) (bs : List Bool) :
    run0 p (count j bs) (A j bs) = some (A 0 (zeros j (next bs))) := by
  induction bs generalizing j with
  | nil =>
    have h := join0 (end_step j) (overflow (j+1))
    simpa only [count,next,zeros_succ] using h
  | cons b bs ih =>
    cases b with
    | false => exact zero_step j bs
    | true => simpa only [count,next,zeros_succ] using join0 (carry j bs) (ih (j+1))

def digits : Nat → List Bool
  | 0 => [false]
  | n+1 => next (digits n)
def C (n : Nat) := A 0 (digits n)
def cost (n : Nat) := count 0 (digits n)
theorem entry : run0 p 114 ⟨0,[],[]⟩ = some (C 0) := by decide
theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := increment 0 (digits n)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 114 cost entry (by intro n; exact count_pos 0 (digits n)) growth m hm
#print axioms never
end BB6.Agent26F412F1BudgetBinary
