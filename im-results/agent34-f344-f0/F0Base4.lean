import SweepPumping
import FARCheck
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344F0.Base4
open BB6Coverage BB6Coverage.Agent31Pump
/-- v=true selects F0=0LB; v=false selects F0=0LC. -/
def table (v : Bool) : PartialMachine := FAR.fromCodes [7,9,0,21,14,10,18,24,23,2,if v then 4 else 8,21]
inductive Digits : List Bool → Prop where
 | nil : Digits []
 | one (b : Bool) : Digits [b]
 | two (b c : Bool) : Digits [b,c]
 | cons (b c : Bool) {L : List Bool} : Digits L → Digits (b::c::false::L)

def F (L : List Bool) : Z0 := ⟨5,false::false::false::L,[]⟩
def E (L : List Bool) (k : Nat) : Z0 := ⟨4,L,true::List.replicate k true ++ [false]⟩
def back (L : List Bool) (k : Nat) : Z0 := ⟨5,false::(List.replicate (k+1) false ++ L),[]⟩

theorem rep_append_false (k : Nat) (L : List Bool) :
 List.replicate k false ++ false::L = false::List.replicate k false ++ L := by
 induction k with
 | zero => rfl
 | succ k ih => simp [List.replicate_succ, ih]

theorem erase (v : Bool) (k : Nat) (L : List Bool) :
 run0 (table v) (k+1) ⟨5,true::L,List.replicate k true ++ [false]⟩ = some (back L k) := by
 induction k generalizing L with
 | zero => rfl
 | succ k ih =>
   have h : run0 (table v) 1 ⟨5,true::L,List.replicate (k+1) true ++ [false]⟩ = some ⟨5,true::false::L,List.replicate k true ++ [false]⟩ := rfl
   have H := join0 h (ih (false::L))
   rw [show k+1+1 = 1+(k+1) by omega]
   simp only [back, List.replicate_succ, List.cons_append] at H ⊢
   rw [rep_append_false k L] at H
   simpa only [List.cons_append] using H

theorem e_zero (v : Bool) (k : Nat) (L : List Bool) :
 run0 (table v) (1+(k+1)) (E (false::L) k) = some (back (true::L) k) := by
 have h : run0 (table v) 1 (E (false::L) k) = some ⟨5,true::true::L,List.replicate k true ++ [false]⟩ := rfl
 exact join0 h (erase v k (true::L))
theorem e_nil (v : Bool) (k : Nat) :
 run0 (table v) (1+(k+1)) (E [] k) = some (back [true] k) := by
 have h : run0 (table v) 1 (E [] k) = some ⟨5,[true,true],List.replicate k true ++ [false]⟩ := rfl
 exact join0 h (erase v k [true])
theorem e_one_zero (v : Bool) (k : Nat) (L : List Bool) :
 run0 (table v) (3+(k+1)) (E (true::false::L) k) = some (back (false::true::L) k) := by
 have h : run0 (table v) 3 (E (true::false::L) k) = some ⟨5,true::false::true::L,List.replicate k true ++ [false]⟩ := rfl
 exact join0 h (erase v k (false::true::L))
theorem e_one (v : Bool) (k : Nat) :
 run0 (table v) (3+(k+1)) (E [true] k) = some (back [false,true] k) := by
 have h : run0 (table v) 3 (E [true] k) = some ⟨5,[true,false,true],List.replicate k true ++ [false]⟩ := rfl
 exact join0 h (erase v k [false,true])
theorem e_carry (v : Bool) (k : Nat) (L : List Bool) :
 run0 (table v) 5 (E (true::true::false::L) k) = some (E L (k+3)) := rfl
theorem e_carry_two (v : Bool) (k : Nat) :
 run0 (table v) 5 (E [true,true] k) = some (E [] (k+3)) := rfl

theorem rep_append_three (k : Nat) (L : List Bool) :
 List.replicate (k+3) false ++ L = List.replicate k false ++ false::false::false::L := by
 induction k with
 | zero => rfl
 | succ k ih =>
   rw [show k+1+3 = (k+3)+1 by omega]
   change false::(List.replicate (k+3) false ++ L) = false::(List.replicate k false ++ false::false::false::L)
   exact congrArg (List.cons false) ih

theorem back_carry (L : List Bool) (k : Nat) :
 back L (k+3) = back (false::false::false::L) k := by
 unfold back
 rw [show k+3+1 = (k+1)+3 by omega]
 exact congrArg (fun xs => (⟨5,false::xs,[]⟩ : Z0)) (rep_append_three (k+1) L)

theorem e_return (v : Bool) {L : List Bool} (h : Digits L) (k : Nat) :
 ∃ n L', 0<n ∧ Digits L' ∧ run0 (table v) n (E L k) = some (back L' k) := by
 induction h generalizing k with
 | nil => exact ⟨1+(k+1),[true],by omega,Digits.one true,e_nil v k⟩
 | one b =>
   cases b
   · exact ⟨1+(k+1),[true],by omega,Digits.one true,e_zero v k []⟩
   · exact ⟨3+(k+1),[false,true],by omega,Digits.two false true,e_one v k⟩
 | two b c =>
   cases b <;> cases c
   · exact ⟨1+(k+1),[true,false],by omega,Digits.two true false,e_zero v k [false]⟩
   · exact ⟨1+(k+1),[true,true],by omega,Digits.two true true,e_zero v k [true]⟩
   · exact ⟨3+(k+1),[false,true],by omega,Digits.two false true,e_one_zero v k []⟩
   · refine ⟨5+(1+(k+3+1)),[false,false,false,true],by omega,Digits.cons false false (Digits.one true),?_⟩
     rw [← back_carry [true] k]
     exact join0 (e_carry_two v k) (e_nil v (k+3))
 | @cons b c T ht ih =>
   cases b <;> cases c
   · exact ⟨1+(k+1),true::false::false::T,by omega,Digits.cons true false ht,e_zero v k (false::false::T)⟩
   · exact ⟨1+(k+1),true::true::false::T,by omega,Digits.cons true true ht,e_zero v k (true::false::T)⟩
   · exact ⟨3+(k+1),false::true::false::T,by omega,Digits.cons false true ht,e_one_zero v k (false::T)⟩
   · obtain ⟨n,U,hn,hU,hr⟩ := ih (k+3)
     refine ⟨5+n,false::false::false::U,by omega,Digits.cons false false hU,?_⟩
     rw [← back_carry U k]
     exact join0 (e_carry v k T) hr

def entryCost (v : Bool) : Nat := if v then 7 else 3
theorem f_entry (v : Bool) (L : List Bool) : run0 (table v) (entryCost v) (F L) = some (E L 1) := by
 cases v <;> rfl

theorem f_return (v : Bool) {L : List Bool} (h : Digits L) :
 ∃ n L', 0<n ∧ Digits L' ∧ run0 (table v) n (F L) = some (F L') := by
 obtain ⟨n,L',hn,hL,hr⟩ := e_return v h 1
 exact ⟨entryCost v+n,L',by omega,hL,join0 (f_entry v L) hr⟩

theorem first (v : Bool) : run0 (table v) 8 ⟨0,[],[]⟩ = some (F [true]) := by cases v <;> decide

theorem live (v : Bool) (n : Nat) : ∃ t L, n≤t ∧ Digits L ∧ run0 (table v) t ⟨0,[],[]⟩ = some (F L) := by
 induction n with
 | zero => exact ⟨8,[true],by decide,Digits.one true,first v⟩
 | succ n ih =>
   obtain ⟨t,L,ht,hL,hr⟩ := ih
   obtain ⟨k,U,hk,hU,hs⟩ := f_return v hL
   exact ⟨t+k,U,by omega,hU,join0 hr hs⟩

theorem never (v : Bool) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
 intro n
 obtain ⟨t,L,ht,_,hr⟩ := live v n
 have hz : (BB6Coverage.Agent50Zipper.zrun (table v) t start).map project = some (F L) :=
   (run_project (table v) t start).trans hr
 cases h : BB6Coverage.Agent50Zipper.zrun (table v) t start with
 | none => simp [h] at hz
 | some z =>
   have H := BB6Coverage.Agent50Zipper.zrun_sound (table v) m hm t start z h
   rw [start_embed] at H
   rw [show t=n+(t-n) by omega,run_append] at H
   cases he : run m n blank with
   | none => simp [he] at H
   | some c => rfl
#print axioms never
end BB6.Agent34F344F0.Base4
