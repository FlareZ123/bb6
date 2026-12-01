import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLCZeroRERadix
open BB6Coverage BB6Coverage.Agent31Pump

def O (n : Nat) : List Bool := rep [true] n
theorem oadd (a b : Nat) : O (a+b) = O a ++ O b := by
  induction a with
  | zero => simp [O, rep]
  | succ a ih =>
    rw [Nat.succ_add]
    change true::O (a+b) = true::O a ++ O b
    rw [ih]
    rfl

theorem ocons (n : Nat) : O (n+1) = true::O n := rfl
theorem oone : O 1 = [true] := rfl
theorem otwo : O 2 = [true,true] := rfl
theorem othree : O 3 = [true,true,true] := rfl
theorem push1 (n : Nat) (R : List Bool) :
    true::(O n++R) = O n++true::R := by
  have h : [true]++O n = O n++[true] := by
    calc
      [true]++O n = O (1+n) := (oadd 1 n).symm
      _ = O (n+1) := by rw [Nat.add_comm 1 n]
      _ = O n++[true] := oadd n 1
  change [true]++(O n++R) = O n++([true]++R)
  rw [← List.append_assoc,h,List.append_assoc]

theorem push2 (n : Nat) (R : List Bool) :
    true::true::(O n++R) = O n++true::true::R := by
  rw [push1 n R,push1 n (true::R)]

theorem sweep (p : PartialMachine) (h : ∀ L R : List Bool,
    run0 p 1 ⟨2,true::L,R⟩ = some ⟨2,L,true::R⟩)
    (n : Nat) (R : List Bool) :
    run0 p n ⟨2,O n++[false],R⟩ = some ⟨2,[false],O n++R⟩ := by
  simpa only [O,List.nil_append,Nat.one_mul] using
    (sweepL p 2 [] [] [true] [true] 1 (by intro L R; exact h L R) n [false] R)

namespace Pair
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,true,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,0⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨true,false,if v then 5 else 4⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none

def A (k : Nat) (R : List Bool) : Z0 := ⟨0,false::(O (2*k)++[false]),R⟩

theorem sw (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨2,O n++[false],R⟩ =
      some ⟨2,[false],O n++R⟩ :=
  sweep (table v) (by intro L R; rfl) n R

theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) 3 ⟨2,[false],true::true::R⟩ = some (A 0 (true::R)) := by rfl

theorem clear111 (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (10+2*k) (A k (true::true::true::R)) =
      some (A 0 (O (2*k)++true::true::false::R)) := by
  have h : run0 (table v) 4 (A k (true::true::true::R)) =
      some ⟨2,O (2*k+3)++[false],false::R⟩ := by rfl
  have h2 := join0 h (sw v (2*k+3) (false::R))
  have hr : O (2*k+3)++false::R = true::true::(true::(O (2*k)++false::R)) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish v (true::(O (2*k)++false::R)))
  have ht : 4+(2*k+3)+3=10+2*k := by omega
  rw [ht] at H
  rw [push2 (2*k) (false::R)] at H
  exact H

theorem clear110 (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) ((if v then 10 else 12)+2*k) (A k (true::true::false::R)) =
      some (A 0 (O (2*k)++true::false::true::R)) := by
  have h : run0 (table v) (if v then 5 else 7) (A k (true::true::false::R)) =
      some ⟨2,O (2*k+2)++[false],false::true::R⟩ := by cases v <;> rfl
  have h2 := join0 h (sw v (2*k+2) (false::true::R))
  have hr : O (2*k+2)++false::true::R = true::true::(O (2*k)++false::true::R) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish v (O (2*k)++false::true::R))
  have ht : (if v then 5 else 7)+(2*k+2)+3=(if v then 10 else 12)+2*k := by cases v <;> simp <;> omega
  rw [ht] at H
  rw [push1 (2*k) (false::true::R)] at H
  exact H

theorem advance (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) 2 (A k (true::false::true::R)) =
      some (A (k+1) (true::R)) := by
  unfold A
  rw [show 2*(k+1)=2*k+2 by omega]
  rfl

theorem lastAdvance (v : Bool) (k : Nat) :
    run0 (table v) 2 (A k [true]) = some (A (k+1) []) := by
  unfold A
  rw [show 2*(k+1)=2*k+2 by omega]
  rfl

theorem blankReturn (v : Bool) (k : Nat) :
    run0 (table v) (12+2*k) (A k []) = some (A 0 (O (2*k+3))) := by
  have h : run0 (table v) 5 (A k []) =
      some ⟨2,O (2*k+4)++[false],[]⟩ := by rfl
  have h2 := join0 h (sw v (2*k+4) [])
  have hr : O (2*k+4)++[] = true::true::O (2*k+2) := by
    simp only [List.append_nil,ocons]
  rw [hr] at h2
  have H := join0 h2 (finish v (O (2*k+2)))
  have ht : 5+(2*k+4)+3=12+2*k := by omega
  rw [ht] at H
  exact H

def cost (v : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => cost v k+(10+2*k)+cost v k+((if v then 10 else 12)+2*k)+cost v k+2

theorem descend (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (cost v k) (A 0 (O (2*k)++true::R)) =
      some (A k (true::R)) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (join0 (join0 (join0 (join0
      (ih (true::true::R)) (clear111 v k R)) (ih (true::false::R)))
      (clear110 v k R)) (ih (false::true::R))) (advance v k R)
    have hp : O (2*(k+1)) = O (2*k)++[true,true] := by
      rw [show 2*(k+1)=2*k+2 by omega,oadd,otwo]
    simpa only [cost,hp,List.append_assoc,List.cons_append,List.nil_append] using h

def family (n : Nat) : Z0 := A 0 (O (2*(2*n+1))++[true])
def epoch (v : Bool) (n : Nat) : Nat := cost v (2*n+1)+2+(12+2*(2*n+2))

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (epoch v n) (family n) = some (family (n+1)) := by
  have h := join0 (join0 (descend v (2*n+1) []) (lastAdvance v (2*n+1))) (blankReturn v (2*n+2))
  have hp : O (2*(2*n+2)+3) = O (2*(2*(n+1)+1))++[true] := by
    rw [show 2*(2*n+2)+3=2*(2*(n+1)+1)+1 by omega,oadd,oone]
  rw [hp] at h
  exact h

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 12 (epoch v) (by cases v <;> rfl)
    (by intro n; simp only [epoch]; omega) (growth v) m hm
namespace V0
def table := Pair.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Pair.never false m hm
end V0
namespace V1
def table := Pair.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Pair.never true m hm
end V1
end Pair

namespace Triple
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some (if v then ⟨false,false,2⟩ else ⟨true,false,1⟩))
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,false,0⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none

def A (k : Nat) (R : List Bool) : Z0 := ⟨0,false::(O (3*k+0)++[false]),R⟩
theorem sw (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨2,O n++[false],R⟩ =
      some ⟨2,[false],O n++R⟩ :=
  sweep (table v) (by intro L R; rfl) n R

theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) 3 ⟨2,[false],true::true::R⟩ =
      some (A 0 (true::R)) := by rfl

theorem clear111 (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (8+3*k) (A k (true::true::true::R)) =
      some (A 0 (O (3*k)++true::false::true::R)) := by
  have h : run0 (table v) 3 (A k (true::true::true::R)) =
      some ⟨2,O (3*k+2)++[false],false::true::R⟩ := by rfl
  have h2 := join0 h (sw v (3*k+2) (false::true::R))
  have hr : O (3*k+2)++false::true::R = true::true::((O (3*k)++false::true::R)) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish v ((O (3*k)++false::true::R)))
  have ht : 3+(3*k+2)+3=8+3*k := by omega
  rw [ht] at H
  rw [push1 (3*k) (false::true::R)] at H
  exact H

theorem clear110 (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (8+3*k) (A k (true::true::false::R)) =
      some (A 0 (O (3*k)++true::false::false::R)) := by
  have h : run0 (table v) 3 (A k (true::true::false::R)) =
      some ⟨2,O (3*k+2)++[false],false::false::R⟩ := by rfl
  have h2 := join0 h (sw v (3*k+2) (false::false::R))
  have hr : O (3*k+2)++false::false::R = true::true::((O (3*k)++false::false::R)) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish v ((O (3*k)++false::false::R)))
  have ht : 3+(3*k+2)+3=8+3*k := by omega
  rw [ht] at H
  rw [push1 (3*k) (false::false::R)] at H
  exact H

theorem clear101 (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) ((if v then 10 else 12)+3*k) (A k (true::false::true::R)) =
      some (A 0 (O (3*k)++true::true::false::R)) := by
  have h : run0 (table v) (if v then 4 else 6) (A k (true::false::true::R)) =
      some ⟨2,O (3*k+3)++[false],false::R⟩ := by cases v <;> rfl
  have h2 := join0 h (sw v (3*k+3) (false::R))
  have hr : O (3*k+3)++false::R = true::true::(true::(O (3*k)++false::R)) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish v (true::(O (3*k)++false::R)))
  have ht : (if v then 4 else 6)+(3*k+3)+3=(if v then 10 else 12)+3*k := by cases v <;> simp <;> omega
  rw [ht] at H
  rw [push2 (3*k) (false::R)] at H
  exact H

theorem advance (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) 3 (A k (true::false::false::R)) =
      some (A (k+1) R) := by
  unfold A
  rw [show 3*(k+1)+0=3*k+3 by omega]
  rfl

theorem blankReturn (v : Bool) (k : Nat) :
    run0 (table v) (12+3*k) (A k []) = some (A 0 (O (3*k+3))) := by
  have h : run0 (table v) 5 (A k []) =
      some ⟨2,O (3*k+4)++[false],[]⟩ := by rfl
  have h2 := join0 h (sw v (3*k+4) [])
  have hr : O (3*k+4)++[] = true::true::O (3*k+2) := by
    simp only [List.append_nil,ocons]
  rw [hr] at h2
  have H := join0 h2 (finish v (O (3*k+2)))
  have ht : 5+(3*k+4)+3=12+3*k := by omega
  rw [ht] at H
  exact H

def cost (v : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => cost v k+(8+3*k)+cost v k+((if v then 10 else 12)+3*k)+cost v k+(8+3*k)+cost v k+3

theorem descend (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (cost v k) (A 0 (O (3*k)++R)) = some (A k R) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (join0 (join0 (join0 (join0 (join0 (join0
      (ih (true::true::true::R)) (clear111 v k R)) (ih (true::false::true::R)))
      (clear101 v k R)) (ih (true::true::false::R))) (clear110 v k R))
      (ih (true::false::false::R))) (advance v k R)
    have hp : O (3*(k+1)) = O (3*k)++[true,true,true] := by
      rw [show 3*(k+1)=3*k+3 by omega,oadd,othree]
    simpa only [cost,hp,List.append_assoc,List.cons_append,List.nil_append] using h

def family (n : Nat) : Z0 := A 0 (O (3*(n+1)))
def epoch (v : Bool) (n : Nat) : Nat := cost v (n+1)+(12+3*(n+1))

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (epoch v n) (family n) = some (family (n+1)) := by
  have h := descend v (n+1) []
  rw [List.append_nil] at h
  have H := join0 h (blankReturn v (n+1))
  have hp : 3*(n+1)+3 = 3*(n+1+1) := by omega
  rw [hp] at H
  exact H

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 12 (epoch v) (by cases v <;> rfl)
    (by intro n; simp only [epoch]; omega) (growth v) m hm
namespace V0
def table := Triple.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Triple.never false m hm
end V0
namespace V1
def table := Triple.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := Triple.never true m hm
end V1
end Triple

namespace TripleFrame
def table (v : Bool) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some (if v then ⟨false,false,2⟩ else ⟨true,false,1⟩))
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨false,false,5⟩)
  | 5,false => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,2⟩)
  | _,_ => none

def A (k : Nat) (R : List Bool) : Z0 := ⟨0,false::(O (3*k+1)++[false]),R⟩
theorem sw (v : Bool) (n : Nat) (R : List Bool) :
    run0 (table v) n ⟨2,O n++[false],R⟩ =
      some ⟨2,[false],O n++R⟩ :=
  sweep (table v) (by intro L R; rfl) n R

theorem finish (v : Bool) (R : List Bool) :
    run0 (table v) 4 ⟨2,[false],true::true::R⟩ =
      some (A 0 (R)) := by rfl

theorem clear111 (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (10+3*k) (A k (true::true::true::R)) =
      some (A 0 (O (3*k)++true::false::true::R)) := by
  have h : run0 (table v) 3 (A k (true::true::true::R)) =
      some ⟨2,O (3*k+3)++[false],false::true::R⟩ := by rfl
  have h2 := join0 h (sw v (3*k+3) (false::true::R))
  have hr : O (3*k+3)++false::true::R = true::true::(true::(O (3*k)++false::true::R)) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish v (true::(O (3*k)++false::true::R)))
  have ht : 3+(3*k+3)+4=10+3*k := by omega
  rw [ht] at H
  rw [push1 (3*k) (false::true::R)] at H
  exact H

theorem clear110 (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (10+3*k) (A k (true::true::false::R)) =
      some (A 0 (O (3*k)++true::false::false::R)) := by
  have h : run0 (table v) 3 (A k (true::true::false::R)) =
      some ⟨2,O (3*k+3)++[false],false::false::R⟩ := by rfl
  have h2 := join0 h (sw v (3*k+3) (false::false::R))
  have hr : O (3*k+3)++false::false::R = true::true::(true::(O (3*k)++false::false::R)) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish v (true::(O (3*k)++false::false::R)))
  have ht : 3+(3*k+3)+4=10+3*k := by omega
  rw [ht] at H
  rw [push1 (3*k) (false::false::R)] at H
  exact H

theorem clear101 (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) ((if v then 12 else 14)+3*k) (A k (true::false::true::R)) =
      some (A 0 (O (3*k)++true::true::false::R)) := by
  have h : run0 (table v) (if v then 4 else 6) (A k (true::false::true::R)) =
      some ⟨2,O (3*k+4)++[false],false::R⟩ := by cases v <;> rfl
  have h2 := join0 h (sw v (3*k+4) (false::R))
  have hr : O (3*k+4)++false::R = true::true::(true::true::(O (3*k)++false::R)) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish v (true::true::(O (3*k)++false::R)))
  have ht : (if v then 4 else 6)+(3*k+4)+4=(if v then 12 else 14)+3*k := by cases v <;> simp <;> omega
  rw [ht] at H
  rw [push2 (3*k) (false::R)] at H
  exact H

theorem advance (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) 3 (A k (true::false::false::R)) =
      some (A (k+1) R) := by
  unfold A
  rw [show 3*(k+1)+1=3*k+4 by omega]
  rfl

theorem blankReturn (v : Bool) (k : Nat) :
    run0 (table v) (14+3*k) (A k []) = some (A 0 (O (3*k+3))) := by
  have h : run0 (table v) 5 (A k []) =
      some ⟨2,O (3*k+5)++[false],[]⟩ := by rfl
  have h2 := join0 h (sw v (3*k+5) [])
  have hr : O (3*k+5)++[] = true::true::O (3*k+3) := by
    simp only [List.append_nil,ocons]
  rw [hr] at h2
  have H := join0 h2 (finish v (O (3*k+3)))
  have ht : 5+(3*k+5)+4=14+3*k := by omega
  rw [ht] at H
  exact H

def cost (v : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => cost v k+(10+3*k)+cost v k+((if v then 12 else 14)+3*k)+cost v k+(10+3*k)+cost v k+3

theorem descend (v : Bool) (k : Nat) (R : List Bool) :
    run0 (table v) (cost v k) (A 0 (O (3*k)++R)) = some (A k R) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    have h := join0 (join0 (join0 (join0 (join0 (join0 (join0
      (ih (true::true::true::R)) (clear111 v k R)) (ih (true::false::true::R)))
      (clear101 v k R)) (ih (true::true::false::R))) (clear110 v k R))
      (ih (true::false::false::R))) (advance v k R)
    have hp : O (3*(k+1)) = O (3*k)++[true,true,true] := by
      rw [show 3*(k+1)=3*k+3 by omega,oadd,othree]
    simpa only [cost,hp,List.append_assoc,List.cons_append,List.nil_append] using h

def family (n : Nat) : Z0 := A 0 (O (3*(n+2)))
def epoch (v : Bool) (n : Nat) : Nat := cost v (n+2)+(14+3*(n+2))

theorem growth (v : Bool) (n : Nat) :
    run0 (table v) (epoch v n) (family n) = some (family (n+1)) := by
  have h := descend v (n+2) []
  rw [List.append_nil] at h
  have H := join0 h (blankReturn v (n+2))
  have hp : 3*(n+2)+3 = 3*(n+1+2) := by omega
  rw [hp] at H
  exact H

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) family 43 (epoch v) (by cases v <;> rfl)
    (by intro n; simp only [epoch]; omega) (growth v) m hm
namespace V0
def table := TripleFrame.table false
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := TripleFrame.never false m hm
end V0
namespace V1
def table := TripleFrame.table true
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := TripleFrame.never true m hm
end V1
end TripleFrame

#print axioms Pair.never
#print axioms Triple.never
#print axioms TripleFrame.never
end BB6.Agent32Raw30OneLCZeroRERadix
