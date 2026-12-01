import SweepPumping
import Raw30OneLCZeroRERadix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneLCZeroRESweep
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent32Raw30OneLCZeroRERadix (O oadd ocons oone otwo othree push1 push2)

namespace Double
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,false => some (some ⟨false,false,4⟩)
  | 4,true => some (some ⟨true,true,0⟩)
  | 5,true => some (some ⟨false,false,3⟩)
  | _,_ => none

def A (k : Nat) (R : List Bool) : Z0 :=
  ⟨0,false::(O (2*k+1)++[false,false]),R⟩

theorem clear0 (R : List Bool) :
    run0 table 16 (A 0 (true::true::R)) = some (A 0 (false::false::R)) := by rfl

theorem advance (k : Nat) (R : List Bool) :
    run0 table 8 (A k (false::false::true::false::R)) =
      some (A (k+1) (false::false::R)) := by
  unfold A
  rw [show 2*(k+1)+1=2*k+3 by omega]
  rfl

theorem lastAdvance (k : Nat) :
    run0 table 8 (A k [false,false,true]) = some (A (k+1) [false,false]) := by
  unfold A
  rw [show 2*(k+1)+1=2*k+3 by omega]
  rfl

theorem sw (n : Nat) (R : List Bool) :
    run0 table n ⟨2,O n++[false,false],R⟩ = some ⟨2,[false,false],O n++R⟩ := by
  simpa only [O,List.nil_append,Nat.one_mul] using
    (sweepL table 2 [] [] [true] [true] 1 (by intro L R; rfl) n [false,false] R)

theorem finish (R : List Bool) :
    run0 table 12 ⟨2,[false,false],true::true::true::R⟩ =
      some (A 0 (true::R)) := by rfl

theorem reset (k : Nat) (R : List Bool) :
    run0 table (26+2*k) (A k (false::false::true::true::true::R)) =
      some (A 0 (O (2*k+3)++false::true::R)) := by
  have h : run0 table 9 (A k (false::false::true::true::true::R)) =
      some ⟨2,O (2*k+5)++[false,false],false::true::R⟩ := by rfl
  have h2 := join0 h (sw (2*k+5) (false::true::R))
  have hr : O (2*k+5)++false::true::R = true::true::true::(O (2*k+2)++false::true::R) := by rfl
  rw [hr] at h2
  have H := join0 h2 (finish (O (2*k+2)++false::true::R))
  have ht : 9+(2*k+5)+12=26+2*k := by omega
  rw [ht] at H
  exact H

theorem blankReturn (k : Nat) :
    run0 table (22+2*k) (A k [false,false]) = some (A 0 (O (2*k+3))) := by
  have h : run0 table 5 (A k [false,false]) =
      some ⟨2,O (2*k+5)++[false,false],[]⟩ := by rfl
  have h2 := join0 h (sw (2*k+5) [])
  have hr : O (2*k+5)++[] = true::true::true::O (2*k+2) := by simp only [List.append_nil,ocons]
  rw [hr] at h2
  have H := join0 h2 (finish (O (2*k+2)))
  have ht : 5+(2*k+5)+12=22+2*k := by omega
  rw [ht] at H
  exact H

def cost : Nat → Nat
  | 0 => 16
  | k+1 => cost k+(26+2*k)+cost k+8

theorem descend (k : Nat) (R : List Bool) :
    run0 table (cost k) (A 0 (O (2*k+2)++true::R)) =
      some (A k (false::false::true::R)) := by
  induction k generalizing R with
  | zero => exact clear0 (true::R)
  | succ k ih =>
    have h := join0 (join0 (join0 (ih (true::true::R)) (reset k R))
      (ih (false::true::R))) (advance k (true::R))
    have hp : O (2*(k+1)+2)=O (2*k+2)++[true,true] := by
      rw [show 2*(k+1)+2=(2*k+2)+2 by omega,oadd,otwo]
    have hr : O (2*k+3)++false::true::R = O (2*k+2)++true::false::true::R := by
      rw [show 2*k+3=(2*k+2)+1 by omega,oadd,oone,List.append_assoc]
      rfl
    -- The intermediate reset is exactly the second recursive entry.
    simpa only [cost,hp,List.append_assoc,List.cons_append,List.nil_append] using h

def family (n : Nat) : Z0 := A 0 (O (2*n+3))
def epoch (n : Nat) : Nat := cost n+8+(22+2*(n+1))

theorem growth (n : Nat) :
    run0 table (epoch n) (family n) = some (family (n+1)) := by
  have h := descend n []
  have hp : O (2*n+2)++[true] = O (2*n+3) := by
    rw [show 2*n+3=(2*n+2)+1 by omega,oadd,oone]
  rw [hp] at h
  exact join0 (join0 h (lastAdvance n)) (blankReturn (n+1))

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 59 epoch (by rfl)
    (by intro n; simp only [epoch]; omega) growth m hm
end Double

namespace Linear
def table : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,false,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,false,2⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,true,4⟩)
  | 4,true => some (some ⟨true,true,3⟩)
  | 5,false => some (some ⟨true,false,0⟩)
  | 5,true => some (some ⟨true,true,2⟩)
  | _,_ => none

def P : List Bool := [true,true]
def Q : List Bool := [true,false]

theorem pairO (n : Nat) : rep P n = O (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    change P ++ rep P n = true::true::O (2*n)
    rw [ih]
    rfl

def A (k n : Nat) : Z0 :=
  ⟨0,false::O k,O (2*n+1)++false::O (k+1)⟩

theorem rightSweep (n : Nat) (L R : List Bool) :
    run0 table (2*n) ⟨3,true::L,rep P n++R⟩ =
      some ⟨3,true::(rep Q n++L),R⟩ := by
  simpa only [List.nil_append,List.cons_append] using
    (sweepR table 3 [true] [] P Q 2 (by intro L R; rfl) n L R)

theorem leftSweep (n : Nat) (L R : List Bool) :
    run0 table (2*n) ⟨0,rep Q n++L,R⟩ =
      some ⟨0,L,rep P n++R⟩ := by
  simpa only [List.nil_append] using
    (sweepL table 0 [] [] Q P 2 (by intro L R; rfl) n L R)

theorem turnSmall (L R : List Bool) :
    run0 table 5 ⟨3,true::L,true::false::R⟩ =
      some ⟨0,L,true::false::true::R⟩ := by rfl

theorem reduce (k n : Nat) :
    run0 table (4*n+9) (A k (n+1)) = some (A (k+1) n) := by
  have h : run0 table 4 (A k (n+1)) =
      some ⟨3,true::false::O (k+1),rep P n++true::false::O (k+1)⟩ := by
    unfold A
    rw [show 2*(n+1)+1=2*n+3 by omega,pairO]
    -- C0 has just crossed the two initial bits; O (2*n+1) remains.
    have hp : O (2*n+3) = true::true::(O (2*n)++[true]) := by
      rw [show 2*n+3=(2*n+2)+1 by omega]
      simp only [ocons,push1]
      rw [show O (2*n+2)=true::true::O (2*n) by rfl]
      simp only [List.cons_append]
    rw [hp]
    simp only [List.cons_append,List.append_assoc]
    rfl
  have h2 := rightSweep n (false::O (k+1)) (true::false::O (k+1))
  have h3 := turnSmall (rep Q n++false::O (k+1)) (O (k+1))
  have h4 := leftSweep n (false::O (k+1)) (true::false::true::O (k+1))
  have H := join0 (join0 (join0 h h2) h3) h4
  have ht : 4+2*n+5+2*n=4*n+9 := by omega
  rw [ht,pairO] at H
  have hp : O (2*n)++true::false::true::O (k+1) =
      O (2*n+1)++false::O (k+2) := by
    rw [show O (2*n+1)=O (2*n)++[true] by rw [oadd,oone]]
    simp only [List.append_assoc,List.cons_append,List.nil_append,ocons]
  rw [hp] at H
  exact H

theorem transferC (n : Nat) (R : List Bool) :
    run0 table n ⟨2,O n,R⟩ = some ⟨2,[],O n++R⟩ := by
  simpa only [O,List.nil_append,List.append_nil,Nat.one_mul] using
    (sweepL table 2 [] [] [true] [true] 1 (by intro L R; rfl) n [] R)

theorem turnLarge (k : Nat) :
    run0 table (5*k+19) (A k 0) = some (A 0 (k+1)) := by
  have h : run0 table 6 (A k 0) = some ⟨2,O (k+3),O (k+1)⟩ := by rfl
  have h2 := transferC (k+3) (O (k+1))
  have hp : O (k+3)++O (k+1) = O (2*(k+1)+2) := by
    rw [← oadd,show k+3+(k+1)=2*(k+1)+2 by omega]
  rw [hp] at h2
  have h3 : run0 table 1 ⟨2,[],O (2*(k+1)+2)⟩ =
      some ⟨3,[true,false],rep P (k+1)++[true]⟩ := by
    rw [pairO]
    have h' : O (2*(k+1)+2) = true::(O (2*(k+1))++[true]) := by
      rw [show 2*(k+1)+2=(2*(k+1)+1)+1 by omega,ocons,oadd,oone]
    rw [h']
    rfl
  have h4 := rightSweep (k+1) [false] [true]
  have h5 : run0 table 5 ⟨3,true::(rep Q (k+1)++[false]),[true]⟩ =
      some ⟨0,rep Q (k+1)++[false],[true,false,true]⟩ := by rfl
  have h6 := leftSweep (k+1) [false] [true,false,true]
  have H := join0 (join0 (join0 (join0 (join0 h h2) h3) h4) h5) h6
  have ht : 6+(k+3)+1+2*(k+1)+5+2*(k+1)=5*k+19 := by omega
  rw [ht,pairO] at H
  have hr : O (2*(k+1))++[true,false,true] =
      O (2*(k+1)+1)++false::O 1 := by rw [oadd,oone]; simp only [List.append_assoc]; rfl
  rw [hr] at H
  exact H

def cost : Nat → Nat → Nat
  | k,0 => 5*k+19
  | k,n+1 => 4*n+9+cost (k+1) n

theorem complete (k n : Nat) :
    run0 table (cost k n) (A k n) = some (A 0 (k+n+1)) := by
  induction n generalizing k with
  | zero => exact turnLarge k
  | succ n ih =>
    have h := join0 (reduce k n) (ih (k+1))
    have he : k+1+n+1=k+(n+1)+1 := by omega
    rw [he] at h
    exact h

theorem positive (k n : Nat) : 0 < cost k n := by
  cases n <;> simp only [cost] <;> omega

def family (n : Nat) : Z0 := A 0 (n+1)
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family 19 (fun n => cost 0 (n+1)) (by rfl)
    (fun n => positive 0 (n+1)) (fun n => complete 0 (n+1)) m hm
end Linear

#print axioms Double.never
#print axioms Linear.never
end BB6.Agent32Raw30OneLCZeroRESweep
