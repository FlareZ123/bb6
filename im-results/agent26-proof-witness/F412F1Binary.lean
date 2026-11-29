import F412Partition
import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1Binary
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump

/-! A finite carry sweep implements a binary counter with four-cell digits.
The terminal marker is 1, and overflow appends a new zero digit. -/
def p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨false,false,4⟩) (1,true) (some ⟨true,true,2⟩)) (4,true) (some ⟨false,true,2⟩)) (5,false) (some ⟨true,true,0⟩)
def O : List Bool := [true,true,true,true]
def Z : List Bool := [false,false,false,false]
def encode : List Bool → List Bool
  | [] => [true]
  | b::bs => b :: false :: false :: false :: encode bs

def zeros : Nat → List Bool → List Bool
  | 0,bs => bs
  | n+1,bs => false :: zeros n bs

def next : List Bool → List Bool
  | [] => [false]
  | false::bs => true::bs
  | true::bs => false::next bs

def A (j : Nat) (bs : List Bool) : Z0 :=
  ⟨0,[false,true,true] ++ rep O j ++ [false,false],encode bs⟩
def B (j : Nat) (r : List Bool) : Z0 :=
  ⟨1,[false,true,true,true] ++ rep O j ++ [false,false],r⟩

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

theorem bfirst (j : Nat) (r : List Bool) :
    run0 p 3 (B j r) = some ⟨1,[true] ++ rep O j ++ [false,false],[true,false,true] ++ r⟩ := by rfl

theorem bmiddle (j : Nat) (r : List Bool) :
    run0 p (12*j) ⟨1,[true] ++ rep O j ++ [false,false],[true,false,true] ++ r⟩ =
    some ⟨1,[true,false,false],[true,false] ++ rep Z j ++ [true] ++ r⟩ := by
  have h := sweepL p 1 [true] [true,false] O Z 12 (by intro l r; rfl) j [false,false] ([true] ++ r)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem blast (j : Nat) (r : List Bool) :
    run0 p 12 ⟨1,[true,false,false],[true,false] ++ rep Z j ++ [true] ++ r⟩ =
    some ⟨0,[false,true,true,false,false],rep Z j ++ [true] ++ r⟩ := by rfl

theorem reset (j : Nat) (r : List Bool) :
    run0 p (3+12*j+12) (B j r) = some ⟨0,[false,true,true,false,false],rep Z j ++ [true] ++ r⟩ :=
  join0 (join0 (bfirst j r) (bmiddle j r)) (blast j r)

theorem carry (j : Nat) (bs : List Bool) :
    run0 p 4 (A j (true::bs)) = some (A (j+1) bs) := by rfl

theorem zero_step (j : Nat) (bs : List Bool) :
    run0 p 1 (A j (false::bs)) = some (B j ([false,false,false] ++ encode bs)) := by rfl

theorem end_step (j : Nat) : run0 p 5 (A j []) = some (B (j+1) []) := by rfl

def count (j : Nat) : List Bool → Nat
  | [] => 5 + (3+12*(j+1)+12)
  | false::bs => 1 + (3+12*j+12)
  | true::bs => 4 + count (j+1) bs

theorem count_pos (j : Nat) (bs : List Bool) : 0 < count j bs := by
  cases bs with
  | nil => simp only [count]; omega
  | cons b bs => cases b <;> simp only [count] <;> omega

theorem increment (j : Nat) (bs : List Bool) :
    run0 p (count j bs) (A j bs) = some (A 0 (zeros j (next bs))) := by
  induction bs generalizing j with
  | nil =>
    have h := join0 (end_step j) (reset (j+1) [])
    change run0 p (count j []) (A j []) = some (A 0 (zeros j [false]))
    rw [← zeros_succ j []]
    simpa only [count,A,rep,List.nil_append,List.append_nil,encode_zeros,encode,List.append_assoc,List.cons_append] using h
  | cons b bs ih =>
    cases b with
    | false =>
      have h := join0 (zero_step j bs) (reset j ([false,false,false] ++ encode bs))
      simpa only [count,next,A,rep,List.nil_append,List.append_nil,encode_zeros,encode,List.append_assoc,List.cons_append] using h
    | true =>
      have h := join0 (carry j bs) (ih (j+1))
      simpa only [count,next,zeros_succ] using h

def digits : Nat → List Bool
  | 0 => []
  | n+1 => next (digits n)
def C (n : Nat) := A 0 (digits n)
def cost (n : Nat) := count 0 (digits n)
theorem entry : run0 p 32 ⟨0,[],[]⟩ = some (C 0) := by decide
theorem growth (n : Nat) : run0 p (cost n) (C n) = some (C (n+1)) := increment 0 (digits n)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p C 32 cost entry (by intro n; exact count_pos 0 (digits n)) growth m hm
#print axioms never
end BB6.Agent26F412F1Binary
