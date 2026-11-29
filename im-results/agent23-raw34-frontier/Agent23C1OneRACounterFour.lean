import SweepPumping
import Raw34Plan
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent50Zipper BB6.Agent50Raw34Plan
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent23C1OneRA.CounterFour

def p : PartialMachine := table [21,18,22,0,11,20,16,23,8,7,6,6]
def P : List Bool := [false,true,true,true,true,true]
def Z : List Bool := [false,false,false,false,false,false]
def M : List Bool := [false,true,true,false]
inductive Word where
 | empty | one | two | three
 | digit (a b : Bool) (tail : Word)
def encode : Word → List Bool
 | .empty => []
 | .one => [true]
 | .two => [false,true]
 | .three => [true,true]
 | .digit a b t => [a,b,false,false,false,false]++encode t
def prependZeros : Nat → Word → Word
 | 0,w => w
 | k+1,w => .digit false false (prependZeros k w)
theorem encode_zeros (k : Nat) (w : Word) : encode (prependZeros k w) = rep Z k++encode w := by
 induction k with
 | zero => rfl
 | succ k ih => simp [prependZeros,encode,rep,Z,ih]
def gate (k : Nat) (w : Word) : Z0 := ⟨2,rep P k++M,encode w⟩
def back (k : Nat) (R : List Bool) : Z0 := ⟨5,rep P k++M,R⟩
theorem entry : run0 p 16 ⟨0,[],[]⟩ = some (gate 0 .two) := by decide +kernel
theorem toggleEmpty (k : Nat) : run0 p 2 (gate k .empty) = some (gate k .one) := by cases k <;> rfl
theorem toggleTwo (k : Nat) : run0 p 2 (gate k .two) = some (gate k .three) := by cases k <;> rfl
theorem toggleDigit (k : Nat) (b : Bool) (w : Word) : run0 p 2 (gate k (.digit false b w)) = some (gate k (.digit true b w)) := by cases k <;> rfl
theorem carryThree (k : Nat) : run0 p 14 (gate k .three) = some (gate (k+1) .empty) := by cases k <;> rfl
theorem carryDigit (k : Nat) (w : Word) : run0 p 14 (gate k (.digit true true w)) = some (gate (k+1) w) := by cases k <;> rfl
theorem turnOne (k : Nat) : run0 p 6 (gate k .one) = some (back k (encode .two)) := by cases k <;> rfl
theorem turnDigit (k : Nat) (w : Word) : run0 p 6 (gate k (.digit true false w)) = some (back k (encode (.digit false true w))) := by cases k <;> rfl
theorem transfer (L R : List Bool) : run0 p 6 ⟨5,P++L,R⟩ = some ⟨5,L,Z++R⟩ := by rfl
theorem finish (R : List Bool) : run0 p 6 ⟨5,M,R⟩ = some ⟨2,M,R⟩ := by rfl
theorem drain (k : Nat) (w : Word) : run0 p (6*k+6) (back k (encode w)) = some (gate 0 (prependZeros k w)) := by
 have h := sweepL p 5 [] [] P Z 6 transfer k M (encode w)
 simp only [List.nil_append] at h
 have H := join0 h (finish (rep Z k++encode w))
 simpa only [back,gate,rep,List.nil_append,encode_zeros] using H
theorem return_gate (k : Nat) (w : Word) : ∃ n k' w', 0<n ∧ run0 p n (gate k w) = some (gate k' w') := by
 cases w with
 | empty => exact ⟨2,k,.one,by omega,toggleEmpty k⟩
 | one => exact ⟨_,0,_,by omega,join0 (turnOne k) (drain k .two)⟩
 | two => exact ⟨2,k,.three,by omega,toggleTwo k⟩
 | three => exact ⟨14,k+1,.empty,by omega,carryThree k⟩
 | digit a b w =>
  cases a with
  | false => exact ⟨2,k,.digit true b w,by omega,toggleDigit k b w⟩
  | true =>
   cases b with
   | false => exact ⟨_,0,_,by omega,join0 (turnDigit k w) (drain k (.digit false true w))⟩
   | true => exact ⟨14,k+1,w,by omega,carryDigit k w⟩
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
 have arbitrary : ∀ k : Nat, ∃ t j w, k ≤ t ∧ run0 p t ⟨0,[],[]⟩ = some (gate j w) := by
   intro k
   induction k with
   | zero => exact ⟨16,0,.two,by omega,entry⟩
   | succ k ih =>
     obtain ⟨t,j,w,ht,hr⟩ := ih
     obtain ⟨n,j',w',hn,h⟩ := return_gate j w
     exact ⟨t+n,j',w',by omega,join0 hr h⟩
 intro n
 obtain ⟨t,j,w,ht,hr⟩ := arbitrary n
 have hz : (zrun p t start).map project = some (gate j w) :=
   (run_project p t start).trans hr
 cases h : zrun p t start with
 | none => simp [h] at hz
 | some z =>
   have H := zrun_sound p m hm t start z h
   rw [start_embed] at H
   rw [show t=n+(t-n) by omega,run_append] at H
   cases he : run m n blank with
   | none => simp [he] at H
   | some c => rfl
#print axioms return_gate
#print axioms never
end BB6.Agent23C1OneRA.CounterFour
