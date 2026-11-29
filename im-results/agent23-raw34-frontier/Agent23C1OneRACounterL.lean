import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1OneRA.CounterL

def p : PartialMachine := table [21,6,22,0,11,20,16,23,25,18,13,2]
def Z : List Bool := [false,false]
def U : List Bool := [false,true]
def encode : List Bool → List Bool
 | [] => []
 | b::bs => (if b then U else Z) ++ encode bs
def next : List Bool → List Bool
 | [] => [true]
 | false::bs => true::bs
 | true::bs => false::next bs
def cost : List Bool → Nat
 | [] => 15
 | false::_ => 15
 | true::bs => 6+cost bs
def gate (bs : List Bool) : Z0 := ⟨0,[true,true,false,true,true]++encode bs,[]⟩
def mid (k : Nat) (bs : List Bool) : Z0 := ⟨4,encode bs,[true]++rep Z k++[true,false,false,false]⟩
def back (k : Nat) (L : List Bool) : Z0 := ⟨5,U++L,[false]++rep Z k++[true,false,false,false]⟩
theorem entry : run0 p 8 ⟨0,[],[]⟩ = some (gate []) := by decide +kernel
theorem enter (bs : List Bool) : run0 p 7 (gate bs) = some (mid 0 bs) := by rfl
theorem carry (k : Nat) (bs : List Bool) : run0 p 4 (mid k (true::bs)) = some (mid (k+1) bs) := by rfl
theorem turnZero (k : Nat) (bs : List Bool) : run0 p 4 (mid k (false::bs)) = some (back k (encode bs)) := by rfl
theorem turnEnd (k : Nat) : run0 p 4 (mid k []) = some (back k []) := by rfl
theorem finish (L : List Bool) : run0 p 11 ⟨5,false::L,[false,true,false,false,false]⟩ = some ⟨0,[true,true,false,true,true,false]++L,[]⟩ := by rfl
theorem drainAux (k : Nat) (L : List Bool) : run0 p (2*k+11) ⟨5,false::L,[false]++rep Z k++[true,false,false,false]⟩ = some ⟨0,[true,true,false,true,true]++rep Z k++false::L,[]⟩ := by
 induction k generalizing L with
 | zero => exact finish L
 | succ k ih =>
  have h : run0 p 2 ⟨5,false::L,[false]++rep Z (k+1)++[true,false,false,false]⟩ = some ⟨5,false::(Z++L),[false]++rep Z k++[true,false,false,false]⟩ := by rfl
  have h := join0 h (ih (Z++L))
  rw [show false::(Z++L)=Z++false::L by rfl] at h
  simpa only [Nat.mul_succ,show 2+(2*k+11)=2*k+2+11 by omega,rep,List.append_assoc,← List.append_assoc (rep Z k) Z (false::L),rep_snoc Z k] using h
theorem encode_replicate (k : Nat) (bs : List Bool) : encode (List.replicate k false++bs) = rep Z k++encode bs := by
 induction k with
 | zero => rfl
 | succ k ih => simp [List.replicate_succ,encode,rep,ih,List.append_assoc]
theorem replicate_snoc (k : Nat) (bs : List Bool) : List.replicate (k+1) false ++ bs = List.replicate k false ++ false :: bs := by
 induction k with
 | zero => rfl
 | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih
theorem drain (k : Nat) (bs : List Bool) : run0 p (2*k+11) (back k (encode bs)) = some (gate (List.replicate k false++true::bs)) := by
 rw [gate,encode_replicate]
 exact drainAux k (true::encode bs)
theorem scan (bs : List Bool) (k : Nat) : run0 p (2*k+cost bs) (mid k bs) = some (gate (List.replicate k false++next bs)) := by
 induction bs generalizing k with
 | nil =>
  have h := join0 (turnEnd k) (drain k [])
  simpa only [cost,next,encode,show 4+(2*k+11)=2*k+15 by omega] using h
 | cons b bs ih =>
  cases b with
  | false =>
   have h := join0 (turnZero k bs) (drain k bs)
   simpa only [cost,next,show 4+(2*k+11)=2*k+15 by omega] using h
  | true =>
   have h := join0 (carry k bs) (ih (k+1))
   rw [replicate_snoc k (next bs)] at h
   simpa only [cost,next,show 4+(2*(k+1)+cost bs)=2*k+(6+cost bs) by omega] using h
theorem return_gate (bs : List Bool) : run0 p (7+cost bs) (gate bs) = some (gate (next bs)) := by
 have h := join0 (enter bs) (scan bs 0)
 simpa only [Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.nil_append] using h
def orbit : Nat → List Bool
 | 0 => []
 | n+1 => next (orbit n)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
 never_of_growth p (fun n => gate (orbit n)) 8 (fun n => 7+cost (orbit n))
   entry (fun n => by omega) (fun n => return_gate (orbit n)) m hm
#print axioms return_gate
#print axioms never
end BB6.Agent23C1OneRA.CounterL
