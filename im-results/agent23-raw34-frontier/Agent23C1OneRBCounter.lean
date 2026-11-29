import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1OneRB.Counter
inductive Variant where | a | b | c | d deriving DecidableEq
-- d is the E/F conjugate of a, included directly to avoid a further dependency.
def p : Variant → PartialMachine
 | .a => table [21,6,22,14,11,21,16,23,19,0,8,7]
 | .b => table [21,0,22,18,11,21,16,23,19,6,8,7]
 | .c => table [21,0,22,18,11,21,16,23,8,7,18,6]
 | .d => table [21,7,22,14,11,21,16,23,8,6,18,0]
def dq : Variant → Fin 6
 | .a | .b => 5
 | .c | .d => 4
def Z : List Bool := [false,false,false,false]
def U : List Bool := [false,true,false,true]
def O : List Bool := [true,true,true,true]
def encode : List Bool → List Bool
 | [] => []
 | b::bs => (if b then U else Z) ++ encode bs
def next : List Bool → List Bool
 | [] => [true]
 | false::bs => true::bs
 | true::bs => false::next bs
def cost : List Bool → Nat
 | [] => 14
 | false::_ => 14
 | true::bs => 8+cost bs
def gate (bs : List Bool) : Z0 := ⟨0,[false,false],encode bs⟩
def mid (k : Nat) (bs : List Bool) : Z0 := ⟨1,[false,true]++rep O k++[false],(encode bs).tail⟩
def back (v : Variant) (k : Nat) (R : List Bool) : Z0 := ⟨dq v,rep O k++[false],[false]++U++R⟩
theorem entry (v : Variant) : run0 (p v) 14 ⟨0,[],[]⟩ = some (gate [true]) := by cases v <;> decide +kernel
theorem enter (v : Variant) (bs : List Bool) : run0 (p v) 1 (gate bs) = some (mid 0 bs) := by
 cases bs with
 | nil => cases v <;> rfl
 | cons b bs => cases b <;> cases v <;> rfl
theorem carry (v : Variant) (k : Nat) (bs : List Bool) : run0 (p v) 4 (mid k (true::bs)) = some (mid (k+1) bs) := by
 cases bs with
 | nil => cases v <;> rfl
 | cons b bs => cases b <;> cases v <;> rfl
theorem turn_zero (v : Variant) (k : Nat) (bs : List Bool) : run0 (p v) 12 (mid k (false::bs)) = some (back v k (encode bs)) := by cases v <;> rfl
theorem turn_end (v : Variant) (k : Nat) : run0 (p v) 12 (mid k []) = some (back v k []) := by cases v <;> rfl
theorem clear (v : Variant) (L R : List Bool) : run0 (p v) 4 ⟨dq v,O++L,[false]++R⟩ = some ⟨dq v,L,[false]++Z++R⟩ := by cases v <;> rfl
theorem finish (v : Variant) (R : List Bool) : run0 (p v) 1 ⟨dq v,[false],[false]++R⟩ = some ⟨0,[false,false],R⟩ := by cases v <;> rfl
theorem drain (v : Variant) (k : Nat) (R : List Bool) : run0 (p v) (4*k+1) (back v k R) = some ⟨0,[false,false],rep Z k++U++R⟩ := by
 have h := sweepL (p v) (dq v) [] [false] O Z 4 (clear v) k [false] (U++R)
 simp only [List.nil_append,List.append_assoc] at h
 have g := finish v (rep Z k++U++R)
 simp only [List.append_assoc] at g
 simpa only [back,List.append_assoc] using join0 h g
theorem encode_replicate (k : Nat) (bs : List Bool) : encode (List.replicate k false++bs) = rep Z k++encode bs := by
 induction k with
 | zero => rfl
 | succ k ih => simp [List.replicate_succ,encode,rep,ih,List.append_assoc]
theorem replicate_snoc (k : Nat) (bs : List Bool) : List.replicate (k+1) false ++ bs = List.replicate k false ++ false :: bs := by
 induction k with
 | zero => rfl
 | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih
theorem scan (v : Variant) (bs : List Bool) (k : Nat) : run0 (p v) (4*k+cost bs-1) (mid k bs) = some (gate (List.replicate k false++next bs)) := by
 induction bs generalizing k with
 | nil =>
   have h := join0 (turn_end v k) (drain v k [])
   simpa only [cost,next,gate,encode_replicate,encode,ite_true,List.append_nil,List.append_assoc,show 12+(4*k+1)=4*k+14-1 by omega] using h
 | cons b bs ih =>
   cases b with
   | false =>
     have h := join0 (turn_zero v k bs) (drain v k (encode bs))
     simpa only [cost,next,gate,encode_replicate,encode,ite_true,List.append_assoc,show 12+(4*k+1)=4*k+14-1 by omega] using h
   | true =>
     have h := join0 (carry v k bs) (ih (k+1))
     rw [replicate_snoc k (next bs)] at h
     have hc : 0<cost bs := by cases bs with | nil => decide | cons b bs => cases b <;> simp [cost] <;> omega
     simpa only [cost,next,show 4+(4*(k+1)+cost bs-1)=4*k+(8+cost bs)-1 by omega] using h
theorem return_gate (v : Variant) (bs : List Bool) : run0 (p v) (cost bs) (gate bs) = some (gate (next bs)) := by
 have h := join0 (enter v bs) (scan v bs 0)
 have hc : 0<cost bs := by cases bs with | nil => decide | cons b bs => cases b <;> simp [cost] <;> omega
 simpa only [Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.nil_append,show 1+(cost bs-1)=cost bs by omega] using h
def orbit : Nat → List Bool
 | 0 => [true]
 | n+1 => next (orbit n)
theorem positive (bs : List Bool) : 0 < cost bs := by
 cases bs with
 | nil => decide
 | cons b bs => cases b <;> simp [cost] <;> omega
theorem never (v : Variant) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
 never_of_growth (p v) (fun n => gate (orbit n)) 14 (fun n => cost (orbit n))
   (entry v) (fun n => positive (orbit n)) (fun n => return_gate v (orbit n)) m hm
#print axioms return_gate
#print axioms never
end BB6.Agent23C1OneRB.Counter
