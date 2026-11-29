import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1OneRA.CounterMarker

def p : PartialMachine := table [21,18,22,0,11,20,16,23,4,19,11,6]
def Z : List Bool := [false,true]
def O : List Bool := [true,true]
def encode : List Bool → List Bool
 | [] => [true]
 | b::bs => (if b then O else Z) ++ encode bs
def next : List Bool → List Bool
 | [] => [false]
 | false::bs => true::bs
 | true::bs => false::next bs
def cost : List Bool → Nat
 | [] => 11
 | false::_ => 6
 | true::bs => 4+cost bs
def gate (bs : List Bool) : Z0 := ⟨3,[true,false],encode bs⟩
def mid (k : Nat) (bs : List Bool) : Z0 := ⟨3,true::(rep O k++[false]),encode bs⟩
def back (k : Nat) (R : List Bool) : Z0 := ⟨4,true::(rep O k++[false]),R⟩
def overflow (k : Nat) : Z0 := ⟨4,true::true::(rep O k++[false]),[true]⟩
theorem entry : run0 p 30 ⟨0,[],[]⟩ = some (gate [false,false]) := by decide +kernel
theorem carry (k : Nat) (bs : List Bool) : run0 p 2 (mid k (true::bs)) = some (mid (k+1) bs) := by rfl
theorem turnZero (k : Nat) (bs : List Bool) : run0 p 4 (mid k (false::bs)) = some (back k (O++encode bs)) := by rfl
theorem turnEnd (k : Nat) : run0 p 5 (mid k []) = some (overflow k) := by rfl
theorem back_eq (k : Nat) (R : List Bool) : back k R = ⟨4,rep O k++[true,false],R⟩ := by
 induction k with
 | zero => rfl
 | succ k ih => simp [back,rep,O] at ih ⊢; exact ih
theorem overflow_eq (k : Nat) : overflow k = ⟨4,rep O k++[true,true,false],[true]⟩ := by
 induction k with
 | zero => rfl
 | succ k ih => simp [overflow,rep,O] at ih ⊢; exact ih
theorem clear (L R : List Bool) : run0 p 2 ⟨4,O++L,R⟩ = some ⟨4,L,Z++R⟩ := by rfl
theorem finish (R : List Bool) : run0 p 2 ⟨4,[true,false],R⟩ = some ⟨3,[true,false],R⟩ := by rfl
theorem finishOverflow (R : List Bool) : run0 p 6 ⟨4,[true,true,false],R⟩ = some ⟨3,[true,false],Z++R⟩ := by rfl
theorem encode_replicate (k : Nat) (bs : List Bool) : encode (List.replicate k false++bs) = rep Z k++encode bs := by
 induction k with
 | zero => rfl
 | succ k ih => simp [List.replicate_succ,encode,rep,ih,List.append_assoc]
theorem replicate_snoc (k : Nat) (bs : List Bool) : List.replicate (k+1) false ++ bs = List.replicate k false ++ false::bs := by
 induction k with
 | zero => rfl
 | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons false) ih
theorem drain (k : Nat) (bs : List Bool) : run0 p (2*k+2) (back k (O++encode bs)) = some (gate (List.replicate k false++true::bs)) := by
 have h := sweepL p 4 [] [] O Z 2 clear k [true,false] (O++encode bs)
 simp only [List.nil_append] at h
 have h := join0 h (finish (rep Z k++(O++encode bs)))
 rw [back_eq]
 simpa only [gate,encode_replicate,encode,ite_true,List.append_assoc] using h
theorem drainOverflow (k : Nat) : run0 p (2*k+6) (overflow k) = some (gate (List.replicate k false++[false])) := by
 have h := sweepL p 4 [] [] O Z 2 clear k [true,true,false] [true]
 simp only [List.nil_append] at h
 have h := join0 h (finishOverflow (rep Z k++[true]))
 rw [gate,encode_replicate]
 change run0 p (2*k+6) (overflow k) = some ⟨3,[true,false],rep Z k++(Z++[true])⟩
 rw [overflow_eq,← List.append_assoc (rep Z k) Z [true],rep_snoc Z k,List.append_assoc]
 exact h
theorem scan (bs : List Bool) (k : Nat) : run0 p (2*k+cost bs) (mid k bs) = some (gate (List.replicate k false++next bs)) := by
 induction bs generalizing k with
 | nil =>
  have h := join0 (turnEnd k) (drainOverflow k)
  simpa only [cost,next,show 5+(2*k+6)=2*k+11 by omega] using h
 | cons b bs ih =>
  cases b with
  | false =>
   have h := join0 (turnZero k bs) (drain k bs)
   simpa only [cost,next,show 4+(2*k+2)=2*k+6 by omega] using h
  | true =>
   have h := join0 (carry k bs) (ih (k+1))
   rw [replicate_snoc k (next bs)] at h
   simpa only [cost,next,show 2+(2*(k+1)+cost bs)=2*k+(4+cost bs) by omega] using h
theorem return_gate (bs : List Bool) : run0 p (cost bs) (gate bs) = some (gate (next bs)) := by
 simpa only [mid,rep,List.nil_append,Nat.mul_zero,Nat.zero_add,List.replicate_zero,gate] using scan bs 0
def orbit : Nat → List Bool
 | 0 => [false,false]
 | n+1 => next (orbit n)
theorem positive (bs : List Bool) : 0 < cost bs := by
 cases bs with | nil => decide | cons b bs => cases b <;> simp [cost] <;> omega
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
 never_of_growth p (fun n => gate (orbit n)) 30 (fun n => cost (orbit n))
   entry (fun n => positive (orbit n)) (fun n => return_gate (orbit n)) m hm
#print axioms return_gate
#print axioms never
end BB6.Agent23C1OneRA.CounterMarker
