import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1OneRA.CounterR

def p : PartialMachine := table [21,18,22,0,11,20,16,23,19,6,10,12]
def M : List Bool := [false,true,true,true,false]
def gate (bs : List Bool) : Z0 := ⟨2,M,bs⟩
def mid (k : Nat) (bs : List Bool) : Z0 := ⟨3,bs.headD false::true::(List.replicate k true++M),bs.tail⟩
def back (k : Nat) (bs : List Bool) : Z0 := ⟨4,true::(List.replicate k true++M),true::bs⟩
def next : List Bool → List Bool
 | [] => [true]
 | false::bs => true::bs
 | true::bs => false::next bs
def scanCost : List Bool → Nat
 | [] => 18
 | false::_ => 18
 | true::bs => 2+scanCost bs
def cost : List Bool → Nat
 | [] => 2
 | false::_ => 2
 | true::bs => 2+scanCost bs
theorem entry : run0 p 21 ⟨0,[],[]⟩ = some (gate [true]) := by decide +kernel
theorem enter (bs : List Bool) : run0 p 2 (gate (true::bs)) = some (mid 0 bs) := by rfl
theorem direct (bs : List Bool) : run0 p 2 (gate (false::bs)) = some (gate (true::bs)) := by rfl
theorem directEnd : run0 p 2 (gate []) = some (gate [true]) := by rfl
theorem carry (k : Nat) (bs : List Bool) : run0 p 1 (mid k (true::bs)) = some (mid (k+1) bs) := by rfl
theorem turnZero (k : Nat) (bs : List Bool) : run0 p 3 (mid k (false::bs)) = some (back k bs) := by rfl
theorem turnEnd (k : Nat) : run0 p 3 (mid k []) = some (back k []) := by rfl
theorem finish (R : List Bool) : run0 p 14 ⟨4,M,R⟩ = some (gate R) := by rfl
theorem drainAux (k : Nat) (R : List Bool) : run0 p (k+14) ⟨4,List.replicate k true++M,R⟩ = some (gate (List.replicate k false++R)) := by
 induction k generalizing R with
 | zero => exact finish R
 | succ k ih =>
  have h : run0 p 1 ⟨4,List.replicate (k+1) true++M,R⟩ = some ⟨4,List.replicate k true++M,false::R⟩ := by rfl
  have h := join0 h (ih (false::R))
  have e : ∀ n, List.replicate n false ++ false::R = List.replicate (n+1) false++R := by
   intro n; induction n with | zero => rfl | succ n ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih
  rw [e k] at h
  simpa only [show 1+(k+14)=k+1+14 by omega] using h
theorem drain (k : Nat) (bs : List Bool) : run0 p (k+15) (back k bs) = some (gate (List.replicate (k+1) false++true::bs)) := by
 simpa only [back,List.replicate_succ,List.cons_append,show k+15=k+1+14 by omega] using drainAux (k+1) (true::bs)
theorem replicate_snoc (k : Nat) (bs : List Bool) : List.replicate (k+1) false ++ bs = List.replicate k false ++ false::bs := by
 induction k with
 | zero => rfl
 | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih
theorem scan (bs : List Bool) (k : Nat) : run0 p (k+scanCost bs) (mid k bs) = some (gate (List.replicate (k+1) false++next bs)) := by
 induction bs generalizing k with
 | nil =>
  have h := join0 (turnEnd k) (drain k [])
  simpa only [scanCost,next,show 3+(k+15)=k+18 by omega] using h
 | cons b bs ih =>
  cases b with
  | false =>
   have h := join0 (turnZero k bs) (drain k bs)
   simpa only [scanCost,next,show 3+(k+15)=k+18 by omega] using h
  | true =>
   have h := join0 (carry k bs) (ih (k+1))
   rw [replicate_snoc (k+1) (next bs)] at h
   simpa only [scanCost,next,show 1+(k+1+scanCost bs)=k+(2+scanCost bs) by omega] using h
theorem return_gate (bs : List Bool) : run0 p (cost bs) (gate bs) = some (gate (next bs)) := by
 cases bs with
 | nil => exact directEnd
 | cons b bs =>
  cases b with
  | false => exact direct bs
  | true =>
   have h := join0 (enter bs) (scan bs 0)
   simpa only [cost,next,Nat.zero_add,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append] using h
def orbit : Nat → List Bool
 | 0 => [true]
 | n+1 => next (orbit n)
theorem positive (bs : List Bool) : 0 < cost bs := by
 cases bs with | nil => decide | cons b bs => cases b <;> simp [cost] <;> omega
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
 never_of_growth p (fun n => gate (orbit n)) 21 (fun n => cost (orbit n))
   entry (fun n => positive (orbit n)) (fun n => return_gate (orbit n)) m hm
#print axioms return_gate
#print axioms never
end BB6.Agent23C1OneRA.CounterR
