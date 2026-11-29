import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1RA.Counter

def p : PartialMachine := table [21,6,22,0,11,8,16,23,19,18,2,10]
def P : List Bool := [false,true,false,true,true,false,false,true]
def Z : List Bool := [false,true,true]
def U : List Bool := [false,false,true]
def I : List Bool := [false,true,false]
def O : List Bool := [true,true,false]
def R0 : List Bool := [false,true,true,false,false,true,false]
def encode : List Bool → List Bool
 | [] => []
 | b::bs => (if b then U else Z) ++ encode bs

def next : List Bool → List Bool
 | [] => [false]
 | false::bs => true::bs
 | true::bs => false::next bs

def cost : List Bool → Nat
 | [] => 17
 | false::_ => 15
 | true::bs => 6 + cost bs

def gate (bs : List Bool) : Z0 := ⟨3,P++encode bs,[]⟩
def mid (k : Nat) (bs : List Bool) : Z0 := ⟨0,[true]++encode bs,rep I k++R0⟩

theorem entry : run0 p 26 ⟨0,[],[]⟩ = some (gate []) := by decide +kernel

theorem enter (bs : List Bool) : run0 p 9 (gate bs) = some (mid 0 bs) := by rfl

theorem carry (k : Nat) (bs : List Bool) : run0 p 3 (mid k (true::bs)) = some (mid (k+1) bs) := by rfl

theorem clear_zero (k : Nat) (bs : List Bool) : run0 p 4 (mid k (false::bs)) = some ⟨0,[false,false,false,true]++encode bs,rep I k++R0⟩ := by rfl

theorem clear_end (k : Nat) : run0 p 6 (mid k []) = some ⟨0,[false,false,true,true],rep I k++R0⟩ := by rfl

theorem turn (L R : List Bool) : run0 p 3 ⟨0,[false,false]++L,I++R⟩ = some ⟨0,[false,false]++O++L,R⟩ := by rfl

theorem finish (L : List Bool) : run0 p 11 ⟨0,[false,false]++L,R0⟩ = some ⟨3,P++[false]++L,[]⟩ := by rfl

theorem rotate (k : Nat) : [false]++rep O k = rep Z k++[false] := by
 induction k with
 | zero => rfl
 | succ k ih =>
   simp only [rep,List.append_assoc]
   rw [← List.append_assoc [false] O (rep O k)]
   change Z ++ ([false] ++ rep O k) = Z ++ (rep Z k ++ [false])
   rw [ih]

theorem encode_replicate (k : Nat) (bs : List Bool) : encode (List.replicate k false++bs) = rep Z k++encode bs := by
 induction k with
 | zero => rfl
 | succ k ih => simp [List.replicate_succ,encode,rep,ih,List.append_assoc]

theorem back (k : Nat) (L : List Bool) : run0 p (3*k+11) ⟨0,[false,false]++L,rep I k++R0⟩ = some ⟨3,P++rep Z k++[false]++L,[]⟩ := by
 have h := sweepR p 0 [false,false] [] I O 3 (by intro L R; exact turn L R) k L R0
 simp only [List.nil_append] at h
 have H := join0 h (finish (rep O k++L))
 simpa only [List.append_assoc,← List.append_assoc [false] (rep O k) L,rotate] using H

theorem replicate_snoc (k : Nat) (bs : List Bool) : List.replicate (k+1) false ++ bs = List.replicate k false ++ false :: bs := by
 induction k with
 | zero => rfl
 | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih

theorem drain (bs : List Bool) (k : Nat) : run0 p (3*k+cost bs) (mid k bs) = some (gate (List.replicate k false++next bs)) := by
 induction bs generalizing k with
 | nil =>
   have h := join0 (clear_end k) (back k [true,true])
   simpa only [cost,next,gate,encode_replicate,encode,Z,List.append_assoc, List.nil_append,List.append_nil,List.cons_append,Bool.false_eq_true,ite_false,show 6+(3*k+11)=3*k+17 by omega] using h
 | cons b bs ih =>
   cases b with
   | false =>
     have h := join0 (clear_zero k bs) (back k ([false,true]++encode bs))
     simpa only [cost,next,gate,encode_replicate,encode,U,List.append_assoc,List.cons_append,List.nil_append,show 4+(3*k+11)=3*k+15 by omega,ite_true] using h
   | true =>
     have h := join0 (carry k bs) (ih (k+1))
     have hr : List.replicate (k+1) false ++ next bs = List.replicate k false ++ false :: next bs := replicate_snoc k (next bs)
     rw [hr] at h
     simpa only [cost,next,show 3+(3*(k+1)+cost bs)=3*k+(6+cost bs) by omega] using h

theorem return_gate (bs : List Bool) : run0 p (9+cost bs) (gate bs) = some (gate (next bs)) := by
 have h := join0 (enter bs) (drain bs 0)
 simpa using h

def orbit : Nat → List Bool
 | 0 => []
 | n+1 => next (orbit n)

theorem period (n : Nat) : run0 p (9+cost (orbit n)) (gate (orbit n)) = some (gate (orbit (n+1))) := return_gate _

theorem positive (n : Nat) : 0 < 9+cost (orbit n) := by omega

theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p (fun n => gate (orbit n)) 26 (fun n => 9+cost (orbit n)) entry positive period m hm

#print axioms return_gate
#print axioms never
end BB6.Agent23C1RA.Counter
