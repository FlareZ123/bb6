import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D122BaseFour
open BB6Coverage BB6Coverage.Agent31Pump

def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,3⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,1⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => none
  | 3,false => some (some ⟨false,false,3⟩)
  | 3,true => some (some ⟨true,true,4⟩)
  | 4,false => some (some ⟨true,false,0⟩)
  | 4,true => some (some ⟨false,true,5⟩)
  | 5,false => some (some ⟨true,false,4⟩)
  | 5,true => some (some ⟨false,true,5⟩)
  | _,_ => none

def Z5 (k : Nat) : List Bool := rep [false,false,false,false,false] k
def O5 (k : Nat) : List Bool := rep [true,true,true,true,true] k

def A (R : List Bool) : Z0 := ⟨0,[false,true],[true,true]++R⟩
def B (k : Nat) (R : List Bool) : Z0 :=
  ⟨1,true::false::(Z5 k++[true,true]),R⟩
def D (k : Nat) (R : List Bool) : Z0 :=
  ⟨3,[false,false]++Z5 k++[true,true],R⟩

theorem z5_comm (k : Nat) (R : List Bool) :
    Z5 k++false::R = false::(Z5 k++R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Z5,rep,List.cons_append,List.nil_append] at *
    rw [ih]

theorem z5_snoc (k : Nat) (R : List Bool) :
    Z5 (k+1)++R = Z5 k++([false,false,false,false,false]++R) := by
  change [false,false,false,false,false]++Z5 k++R =
    Z5 k++([false,false,false,false,false]++R)
  simp only [List.cons_append,List.nil_append,z5_comm]

theorem start (R : List Bool) :
    run0 table 2 (A R) = some (B 0 R) := by rfl

theorem carry (k : Nat) (R : List Bool) :
    run0 table 5 (B k ([true,true,true,true,true]++R)) = some (B (k+1) R) := by rfl

theorem pre0 (k : Nat) (R : List Bool) :
    run0 table 8 (B k ([false,false,false,false,false]++R)) =
    some (D k ([true,true,false,false,false]++R)) := by rfl

theorem pre1 (k : Nat) (R : List Bool) :
    run0 table 12 (B k ([true,true,false,false,false]++R)) =
    some (D k ([false,false,true,true,false]++R)) := by rfl

theorem pre2 (k : Nat) (R : List Bool) :
    run0 table 12 (B k ([false,false,true,true,false]++R)) =
    some (D k ([true,true,true,true,true]++R)) := by rfl

theorem pre_nil (k : Nat) :
    run0 table 8 (B k []) = some (D k [true,true,false]) := by rfl

theorem pre_short1 (k : Nat) :
    run0 table 12 (B k [true,true,false]) =
    some (D k [false,false,true,true,false]) := by rfl

theorem d_one (L R : List Bool) :
    run0 table 5 ⟨3,[false,false,false,false,false]++L,R⟩ =
    some ⟨3,L,[false,false,false,false,false]++R⟩ := by rfl

theorem d_sweep (k : Nat) (L R : List Bool) :
    run0 table (5*k) ⟨3,Z5 k++L,R⟩ = some ⟨3,L,Z5 k++R⟩ := by
  simpa only [Z5,List.nil_append] using
    sweepL table 3 [] [] [false,false,false,false,false]
      [false,false,false,false,false] 5 (by intro a b; exact d_one a b) k L R

theorem tail (R : List Bool) :
    run0 table 10 ⟨3,[false,false,true,true],R⟩ = some (A R) := by rfl

theorem reset (k : Nat) (R : List Bool) :
    run0 table (5*k+10) (D k R) = some (A (Z5 k++R)) := by
  have h : run0 table (5*k) (D k R) =
      some ⟨3,[false,false,true,true],Z5 k++R⟩ := by
    simpa only [D,List.cons_append,List.nil_append,z5_comm] using
      d_sweep k [false,false,true,true] R
  exact join0 h (tail (Z5 k++R))

inductive Pos where
  | one | two | three
  | d0 : Pos → Pos
  | d1 : Pos → Pos
  | d2 : Pos → Pos
  | d3 : Pos → Pos

def enc : Pos → List Bool
  | .one => [true,true,false]
  | .two => [false,false,true,true,false]
  | .three => [true,true,true,true,true]
  | .d0 p => [false,false,false,false,false]++enc p
  | .d1 p => [true,true,false,false,false]++enc p
  | .d2 p => [false,false,true,true,false]++enc p
  | .d3 p => [true,true,true,true,true]++enc p

def increment : Pos → Pos
  | .one => .two
  | .two => .three
  | .three => .d0 .one
  | .d0 p => .d1 p
  | .d1 p => .d2 p
  | .d2 p => .d3 p
  | .d3 p => .d0 (increment p)

def cost : Pos → Nat
  | .one => 24
  | .two => 24
  | .three => 30
  | .d0 _ => 20
  | .d1 _ => 24
  | .d2 _ => 24
  | .d3 p => cost p + 10

theorem stepB (p : Pos) (k : Nat) :
    run0 table (cost p - 2 + 5*k) (B k (enc p)) =
    some (A (Z5 k++enc (increment p))) := by
  induction p generalizing k with
  | one =>
    rw [show cost Pos.one-2+5*k=12+(5*k+10) by simp [cost]; omega]
    exact join0 (pre_short1 k) (reset k [false,false,true,true,false])
  | two =>
    rw [show cost Pos.two-2+5*k=12+(5*k+10) by simp [cost]; omega]
    exact join0 (pre2 k []) (reset k [true,true,true,true,true])
  | three =>
    rw [show cost Pos.three-2+5*k=5+(8+(5*(k+1)+10)) by simp [cost]; omega]
    have h := join0 (carry k []) (join0 (pre_nil (k+1)) (reset (k+1) [true,true,false]))
    simpa only [enc,increment,z5_snoc,List.append_nil] using h
  | d0 p =>
    rw [show cost (Pos.d0 p)-2+5*k=8+(5*k+10) by simp [cost]; omega]
    exact join0 (pre0 k (enc p)) (reset k ([true,true,false,false,false]++enc p))
  | d1 p =>
    rw [show cost (Pos.d1 p)-2+5*k=12+(5*k+10) by simp [cost]; omega]
    exact join0 (pre1 k (enc p)) (reset k ([false,false,true,true,false]++enc p))
  | d2 p =>
    rw [show cost (Pos.d2 p)-2+5*k=12+(5*k+10) by simp [cost]; omega]
    exact join0 (pre2 k (enc p)) (reset k ([true,true,true,true,true]++enc p))
  | d3 p ih =>
    have hc : 2 ≤ cost p := by cases p <;> simp [cost] <;> omega
    rw [show cost (Pos.d3 p)-2+5*k=5+(cost p-2+5*(k+1)) by simp only [cost]; omega]
    have h := join0 (carry k (enc p)) (ih (k+1))
    simpa only [enc,increment,z5_snoc] using h

theorem counter_step (p : Pos) :
    run0 table (cost p) (A (enc p)) = some (A (enc (increment p))) := by
  have hc : 2 ≤ cost p := by cases p <;> simp [cost] <;> omega
  rw [show cost p=2+(cost p-2+5*0) by omega]
  exact join0 (start (enc p)) (stepB p 0)

def digits : Nat → Pos
  | 0 => .one
  | n+1 => increment (digits n)

theorem entry : run0 table 33 ⟨0,[],[]⟩ = some (A (enc Pos.one)) := by rfl

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table (fun n => A (enc (digits n))) 33 (fun n => cost (digits n))
    entry (by intro n; cases digits n <;> simp [cost] <;> omega)
    (by intro n; exact counter_step (digits n)) m hm

#print axioms entry
#print axioms counter_step
#print axioms never
end BB6.Agent29D122BaseFour
