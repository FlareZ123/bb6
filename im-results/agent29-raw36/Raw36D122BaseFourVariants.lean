import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent29D122BaseFourVariants
open BB6Coverage BB6Coverage.Agent31Pump

inductive Variant where
  | lc | ld | le | rd | re

def table_lc : PartialMachine := fun s => match s.1.val,s.2 with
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
  | 5,false => some (some ⟨true,false,2⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def table_ld : PartialMachine := fun s => match s.1.val,s.2 with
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
  | 5,false => some (some ⟨true,false,3⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def table_le : PartialMachine := fun s => match s.1.val,s.2 with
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
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def table_rd : PartialMachine := fun s => match s.1.val,s.2 with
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
  | 5,false => some (some ⟨true,true,3⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none

def table_re : PartialMachine := fun s => match s.1.val,s.2 with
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
  | 5,false => some (some ⟨true,true,4⟩)
  | 5,true => some (some ⟨true,false,0⟩)
  | _,_ => none


def table : Variant → PartialMachine
  | .lc => table_lc
  | .ld => table_ld
  | .le => table_le
  | .rd => table_rd
  | .re => table_re

def width : Variant → Nat
  | .ld | .le => 5
  | _ => 6

def block0 : Variant → List Bool
  | .ld | .le => [false,false,false,false,false]
  | _ => [false,false,false,false,false,false]

def block1 : Variant → List Bool
  | .ld | .le => [true,true,false,false,false]
  | _ => [true,true,false,false,false,false]

def block2 : Variant → List Bool
  | .ld | .le => [false,false,true,true,false]
  | _ => [false,false,true,true,false,false]

def block3 : Variant → List Bool
  | .ld | .le => [true,true,true,true,true]
  | _ => [true,true,true,true,true,true]

def Z (v : Variant) (k : Nat) : List Bool := rep (block0 v) k

def A (R : List Bool) : Z0 := ⟨0,[false,true],true::R⟩
def B (v : Variant) (k : Nat) (R : List Bool) : Z0 :=
  ⟨1,true::(Z v k++[true,true]),R⟩
def D (v : Variant) (k : Nat) (R : List Bool) : Z0 :=
  ⟨3,false::(Z v k++[true,true]),R⟩

theorem z_comm (v : Variant) (k : Nat) (R : List Bool) :
    Z v k++false::R = false::(Z v k++R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases v <;> simp only [Z,block0,rep,List.cons_append,List.nil_append] at * <;> rw [ih]

theorem z_snoc (v : Variant) (k : Nat) (R : List Bool) :
    Z v (k+1)++R = Z v k++(block0 v++R) := by
  have h : Z v (k+1)++R = block0 v++(Z v k++R) := by
    simp only [Z,rep,List.append_assoc]
  rw [h]
  cases v <;> simp only [block0,List.cons_append,List.nil_append,z_comm]

theorem start (v : Variant) (R : List Bool) :
    run0 (table v) 1 (A R) = some (B v 0 R) := by cases v <;> rfl

theorem carry (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (width v) (B v k (block3 v++R)) =
    some (B v (k+1) R) := by cases v <;> rfl

theorem pre0 (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) 8 (B v k (block0 v++R)) =
    some (D v k (block1 v++R)) := by cases v <;> rfl

theorem pre1 (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) 12 (B v k (block1 v++R)) =
    some (D v k (block2 v++R)) := by cases v <;> rfl

def pre2Cost : Variant → Nat
  | .lc | .rd => 18
  | .ld => 14
  | .le => 12
  | .re => 16

theorem pre2 (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (pre2Cost v) (B v k (block2 v++R)) =
    some (D v k (block3 v++R)) := by cases v <;> rfl

theorem pre_nil (v : Variant) (k : Nat) :
    run0 (table v) 8 (B v k []) = some (D v k [true,true,false]) := by cases v <;> rfl

theorem pre_short1 (v : Variant) (k : Nat) :
    run0 (table v) 12 (B v k [true,true,false]) =
    some (D v k [false,false,true,true,false]) := by cases v <;> rfl

theorem pre_short2 (v : Variant) (k : Nat) :
    run0 (table v) (pre2Cost v) (B v k [false,false,true,true,false]) =
    some (D v k (block3 v)) := by cases v <;> rfl

theorem d_one (v : Variant) (L R : List Bool) :
    run0 (table v) (width v) ⟨3,block0 v++L,R⟩ =
    some ⟨3,L,block0 v++R⟩ := by cases v <;> rfl

theorem d_sweep (v : Variant) (k : Nat) (L R : List Bool) :
    run0 (table v) (width v*k) ⟨3,Z v k++L,R⟩ =
    some ⟨3,L,Z v k++R⟩ := by
  simpa only [Z,List.nil_append] using
    sweepL (table v) 3 [] [] (block0 v) (block0 v) (width v)
      (by intro a b; exact d_one v a b) k L R

theorem tail (v : Variant) (R : List Bool) :
    run0 (table v) 7 ⟨3,[false,true,true],R⟩ = some (A R) := by cases v <;> rfl

theorem reset (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (width v*k+7) (D v k R) =
    some (A (Z v k++R)) := by
  have h : run0 (table v) (width v*k) (D v k R) =
      some ⟨3,[false,true,true],Z v k++R⟩ := by
    simpa only [D,List.cons_append,List.nil_append,z_comm] using
      d_sweep v k [false,true,true] R
  exact join0 h (tail v (Z v k++R))

inductive Pos where
  | one | two | three
  | d0 : Pos → Pos
  | d1 : Pos → Pos
  | d2 : Pos → Pos
  | d3 : Pos → Pos

def enc (v : Variant) : Pos → List Bool
  | .one => [true,true,false]
  | .two => [false,false,true,true,false]
  | .three => block3 v
  | .d0 p => block0 v++enc v p
  | .d1 p => block1 v++enc v p
  | .d2 p => block2 v++enc v p
  | .d3 p => block3 v++enc v p

def increment : Pos → Pos
  | .one => .two
  | .two => .three
  | .three => .d0 .one
  | .d0 p => .d1 p
  | .d1 p => .d2 p
  | .d2 p => .d3 p
  | .d3 p => .d0 (increment p)

def cost (v : Variant) : Pos → Nat
  | .one => 20
  | .two => pre2Cost v + 8
  | .three => 16 + 2*width v
  | .d0 _ => 16
  | .d1 _ => 20
  | .d2 _ => pre2Cost v + 8
  | .d3 p => cost v p + 2*width v

theorem stepB (v : Variant) (p : Pos) (k : Nat) :
    run0 (table v) (cost v p - 1 + width v*k) (B v k (enc v p)) =
    some (A (Z v k++enc v (increment p))) := by
  induction p generalizing k with
  | one =>
    rw [show cost v Pos.one-1+width v*k=12+(width v*k+7) by simp [cost]; omega]
    exact join0 (pre_short1 v k) (reset v k [false,false,true,true,false])
  | two =>
    rw [show cost v Pos.two-1+width v*k=pre2Cost v+(width v*k+7) by simp [cost]; omega]
    exact join0 (pre_short2 v k) (reset v k (block3 v))
  | three =>
    rw [show cost v Pos.three-1+width v*k=width v+(8+(width v*(k+1)+7)) by simp [cost,Nat.mul_succ]; omega]
    have h := join0 (carry v k []) (join0 (pre_nil v (k+1)) (reset v (k+1) [true,true,false]))
    simpa only [enc,increment,z_snoc,List.append_nil] using h
  | d0 p =>
    rw [show cost v (Pos.d0 p)-1+width v*k=8+(width v*k+7) by simp [cost]; omega]
    exact join0 (pre0 v k (enc v p)) (reset v k (block1 v++enc v p))
  | d1 p =>
    rw [show cost v (Pos.d1 p)-1+width v*k=12+(width v*k+7) by simp [cost]; omega]
    exact join0 (pre1 v k (enc v p)) (reset v k (block2 v++enc v p))
  | d2 p =>
    rw [show cost v (Pos.d2 p)-1+width v*k=pre2Cost v+(width v*k+7) by simp [cost]; omega]
    exact join0 (pre2 v k (enc v p)) (reset v k (block3 v++enc v p))
  | d3 p ih =>
    have hc : 1 ≤ cost v p := by cases v <;> cases p <;> simp [cost,width,pre2Cost] <;> omega
    rw [show cost v (Pos.d3 p)-1+width v*k=width v+(cost v p-1+width v*(k+1)) by simp only [cost,Nat.mul_succ]; omega]
    have h := join0 (carry v k (enc v p)) (ih (k+1))
    simpa only [enc,increment,z_snoc] using h

theorem counter_step (v : Variant) (p : Pos) :
    run0 (table v) (cost v p) (A (enc v p)) =
    some (A (enc v (increment p))) := by
  have hc : 1 ≤ cost v p := by cases v <;> cases p <;> simp [cost,width,pre2Cost] <;> omega
  rw [show cost v p=1+(cost v p-1+width v*0) by simp; omega]
  exact join0 (start v (enc v p)) (stepB v p 0)

def digits : Nat → Pos
  | 0 => .one
  | n+1 => increment (digits n)

theorem entry (v : Variant) :
    run0 (table v) 27 ⟨0,[],[]⟩ = some (A (enc v Pos.one)) := by cases v <;> rfl

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun n => A (enc v (digits n))) 27 (fun n => cost v (digits n))
    (entry v) (by intro n; cases v <;> cases digits n <;> simp [cost,width,pre2Cost] <;> omega)
    (by intro n; exact counter_step v (digits n)) m hm

#print axioms entry
#print axioms counter_step
#print axioms never
end BB6.Agent29D122BaseFourVariants
