import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1OneRA.Counter3
inductive Variant where | a | b | c deriving DecidableEq
def p : Variant → PartialMachine
 | .a => table [21,3,22,6,11,20,16,23,19,0,9,7]
 | .b => table [21,3,22,7,11,20,16,23,9,6,18,0]
 | .c => table [21,6,22,0,11,20,16,23,19,12,8,7]
def Z : List Bool := [false,false,false]
def U : List Bool := [true,false,false]
def O : List Bool := [true,true,true]
def encode : List Bool → List Bool
 | [] => []
 | b::bs => (if b then U else Z) ++ encode bs
def next : List Bool → List Bool
 | [] => [true]
 | false::bs => true::bs
 | true::bs => false::next bs
def gate (v : Variant) (bs : List Bool) : Z0 :=
 match v with
 | .a | .b => ⟨1,[false,false],encode bs⟩
 | .c => ⟨0,[false,false],false::encode bs⟩
def mark : Variant → List Bool
 | .a | .b => [false]
 | .c => [true,false]
def mid (v : Variant) (k : Nat) (bs : List Bool) : Z0 := ⟨1,[false]++rep O k++mark v,encode bs⟩
def dq : Variant → Fin 6 | .a | .c => 5 | .b => 4
def backMark : Variant → List Bool | .a | .b => [true,false] | .c => [true,true,false]
def back (v : Variant) (k : Nat) (R : List Bool) : Z0 := ⟨dq v,true::(rep O k++mark v),U++R⟩
def enterCost : Variant → Nat | .a | .b => 0 | .c => 1
def turnCost : Variant → Nat | .a | .b => 10 | .c => 16
def finishCost : Variant → Nat | .a | .b => 2 | .c => 3
def cost (v : Variant) : List Bool → Nat
 | [] => turnCost v + finishCost v
 | false::_ => turnCost v + finishCost v
 | true::bs => 6 + cost v bs

theorem entryA : run0 (p .a) 42 ⟨0,[],[]⟩ = some (gate .a [false,true]) := by decide +kernel
theorem entryB : run0 (p .b) 42 ⟨0,[],[]⟩ = some (gate .b [false,true]) := by decide +kernel
theorem entryC : run0 (p .c) 20 ⟨0,[],[]⟩ = some (gate .c [true]) := by decide +kernel
theorem enter (v : Variant) (bs : List Bool) : run0 (p v) (enterCost v) (gate v bs) = some (mid v 0 bs) := by cases v <;> rfl
theorem carry (v : Variant) (k : Nat) (bs : List Bool) : run0 (p v) 3 (mid v k (true::bs)) = some (mid v (k+1) bs) := by cases v <;> rfl
theorem turnZero (v : Variant) (k : Nat) (bs : List Bool) : run0 (p v) (turnCost v) (mid v k (false::bs)) = some (back v k (encode bs)) := by cases v <;> rfl
theorem turnEnd (v : Variant) (k : Nat) : run0 (p v) (turnCost v) (mid v k []) = some (back v k []) := by cases v <;> rfl
theorem back_eq (v : Variant) (k : Nat) (R : List Bool) : back v k R = ⟨dq v,rep O k++backMark v,U++R⟩ := by
 induction k with
 | zero => cases v <;> rfl
 | succ k ih =>
  cases v <;> simp [back,rep,O,mark,backMark] at ih ⊢ <;> exact ih
theorem clear (v : Variant) (L R : List Bool) : run0 (p v) 3 ⟨dq v,O++L,R⟩ = some ⟨dq v,L,Z++R⟩ := by cases v <;> rfl
theorem finish (v : Variant) (bs : List Bool) : run0 (p v) (finishCost v) ⟨dq v,backMark v,encode bs⟩ = some (gate v bs) := by cases v <;> rfl
theorem encode_replicate (k : Nat) (bs : List Bool) : encode (List.replicate k false++bs) = rep Z k++encode bs := by
 induction k with
 | zero => rfl
 | succ k ih => simp [List.replicate_succ,encode,rep,ih,List.append_assoc]
theorem replicate_snoc (k : Nat) (bs : List Bool) : List.replicate (k+1) false ++ bs = List.replicate k false ++ false :: bs := by
 induction k with
 | zero => rfl
 | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih
theorem drain (v : Variant) (k : Nat) (bs : List Bool) : run0 (p v) (3*k+finishCost v) (back v k (encode bs)) = some (gate v (List.replicate k false++true::bs)) := by
 have h := sweepL (p v) (dq v) [] [] O Z 3 (clear v) k (backMark v) (U++encode bs)
 simp only [List.nil_append] at h
 have g := finish v (List.replicate k false++true::bs)
 rw [encode_replicate] at g
 simp only [encode,ite_true] at g
 rw [back_eq]
 simpa only [List.append_assoc] using join0 h g
theorem scan (v : Variant) (bs : List Bool) (k : Nat) : run0 (p v) (3*k+cost v bs) (mid v k bs) = some (gate v (List.replicate k false++next bs)) := by
 induction bs generalizing k with
 | nil =>
  have h := join0 (turnEnd v k) (drain v k [])
  simpa only [cost,next,encode,show turnCost v+(3*k+finishCost v)=3*k+(turnCost v+finishCost v) by omega] using h
 | cons b bs ih =>
  cases b with
  | false =>
   have h := join0 (turnZero v k bs) (drain v k bs)
   simpa only [cost,next,show turnCost v+(3*k+finishCost v)=3*k+(turnCost v+finishCost v) by omega] using h
  | true =>
   have h := join0 (carry v k bs) (ih (k+1))
   rw [replicate_snoc k (next bs)] at h
   simpa only [cost,next,show 3+(3*(k+1)+cost v bs)=3*k+(6+cost v bs) by omega] using h
theorem return_gate (v : Variant) (bs : List Bool) : run0 (p v) (enterCost v+cost v bs) (gate v bs) = some (gate v (next bs)) := by
 have h := join0 (enter v bs) (scan v bs 0)
 simpa only [Nat.mul_zero,Nat.zero_add,List.replicate_zero,List.nil_append] using h

def start : Variant → List Bool | .a | .b => [false,true] | .c => [true]
def entryTime : Variant → Nat | .a | .b => 42 | .c => 20
theorem entry (v : Variant) : run0 (p v) (entryTime v) ⟨0,[],[]⟩ = some (gate v (start v)) := by cases v <;> first | exact entryA | exact entryB | exact entryC
def orbit (v : Variant) : Nat → List Bool
 | 0 => start v
 | n+1 => next (orbit v n)
theorem positive (v : Variant) (bs : List Bool) : 0 < enterCost v + cost v bs := by
 cases bs with
 | nil => cases v <;> decide
 | cons b bs => cases b <;> cases v <;> simp [cost,enterCost,turnCost,finishCost] <;> omega
theorem never (v : Variant) (m : Machine) (hm : compatible (p v) m) : NeverHalts m :=
 never_of_growth (p v) (fun n => gate v (orbit v n)) (entryTime v) (fun n => enterCost v+cost v (orbit v n))
   (entry v) (fun n => positive v (orbit v n)) (fun n => return_gate v (orbit v n)) m hm
#print axioms return_gate
#print axioms never
end BB6.Agent23C1OneRA.Counter3
