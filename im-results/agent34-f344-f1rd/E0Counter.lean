import SweepPumping
import FARCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34E0Counter
open BB6Coverage BB6Coverage.Agent31Pump

def table (f : Nat) : PartialMachine := FAR.fromCodes [7,9,0,21,14,10,18,24,17,2,f,21]

def ones : Nat → List Bool
  | 0 => []
  | n+1 => true :: ones n

def zeros : Nat → List Bool
  | 0 => []
  | n+1 => false :: zeros n

inductive Word where
  | nil
  | one
  | two (a : Bool)
  | cons (a b : Bool) (tail : Word)

def Word.bits : Word → List Bool
  | .nil => []
  | .one => [true]
  | .two a => [a,true]
  | .cons a b w => a :: b :: false :: w.bits

def Word.inc : Word → Word
  | .nil => .one
  | .one => .two false
  | .two false => .two true
  | .two true => .cons false false .one
  | .cons false b w => .cons true b w
  | .cons true false w => .cons false true w
  | .cons true true w => .cons false false w.inc

def E (l r : List Bool) : Z0 := ⟨4,l,r⟩
def F (l r : List Bool) : Z0 := ⟨5,l,r⟩

theorem zeros_snoc (k : Nat) (l : List Bool) : zeros k ++ false::l = zeros (k+1) ++ l := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change false :: (zeros k ++ false::l) = false :: (zeros (k+1) ++ l)
    rw [ih]

def ray (k : Nat) : List Bool := ones k ++ [false]

theorem sweep (f : Nat) (k : Nat) (l : List Bool) :
    run0 (table f) (k+1) (F (true::l) (ray k)) = some (F (false::(zeros (k+1)++l)) []) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h : run0 (table f) 1 (F (true::l) (ray (k+1))) = some (F (true::false::l) (ray k)) := rfl
    have hj := join0 h (ih (false::l))
    rw [zeros_snoc] at hj
    simpa only [show 1+(k+1)=k+1+1 by omega] using hj

theorem zeroDigit (f : Nat) (k : Nat) (l : List Bool) :
    run0 (table f) (k+4) (E (false::l) (ray (k+1))) = some (F (false::(zeros (k+1)++true::l)) []) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : run0 (table f) 4 (E (false::l) (ray (k+2))) = some (F (true::false::true::l) (ray k)) := rfl
    have hs := join0 h (sweep f k (false::true::l))
    rw [zeros_snoc] at hs
    simpa only [show 4+(k+1)=k+1+4 by omega] using hs

theorem nilDigit (f : Nat) (k : Nat) :
    run0 (table f) (k+4) (E [] (ray (k+1))) = some (F (false::(zeros (k+1)++[true])) []) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : run0 (table f) 4 (E [] (ray (k+2))) = some (F [true,false,true] (ray k)) := rfl
    have hs := join0 h (sweep f k [false,true])
    rw [zeros_snoc] at hs
    simpa only [show 4+(k+1)=k+1+4 by omega] using hs

theorem oneDigit (f : Nat) (k : Nat) (l : List Bool) :
    run0 (table f) (k+4) (E (true::false::l) (ray (k+1))) = some (F (false::(zeros (k+1)++false::true::l)) []) := by
  have h : run0 (table f) 3 (E (true::false::l) (ray (k+1))) = some (F (true::false::true::l) (ray k)) := rfl
  rw [show k+4=3+(k+1) by omega]
  exact join0 h (sweep f k (false::true::l))

theorem singleDigit (f : Nat) (k : Nat) :
    run0 (table f) (k+4) (E [true] (ray (k+1))) = some (F (false::(zeros (k+1)++[false,true])) []) := by
  have h : run0 (table f) 3 (E [true] (ray (k+1))) = some (F [true,false,true] (ray k)) := rfl
  rw [show k+4=3+(k+1) by omega]
  exact join0 h (sweep f k [false,true])

theorem carry (f : Nat) (k : Nat) (l : List Bool) :
    run0 (table f) 5 (E (true::true::false::l) (ray (k+1))) = some (E l (ray (k+4))) := rfl

theorem carryEnd (f : Nat) (k : Nat) :
    run0 (table f) 5 (E [true,true] (ray (k+1))) = some (E [] (ray (k+4))) := rfl

theorem carry_zeros (k : Nat) (l : List Bool) :
    zeros (k+4) ++ l = zeros (k+1) ++ false::false::false::l := by
  rw [zeros_snoc,zeros_snoc,zeros_snoc]

theorem increment (f : Nat) (w : Word) (k : Nat) :
    ∃ t : Nat, 0<t ∧ run0 (table f) t (E w.bits (ray (k+1))) = some (F (false::(zeros (k+1)++w.inc.bits)) []) := by
  induction w generalizing k with
  | nil => exact ⟨k+4,by omega,nilDigit f k⟩
  | one => exact ⟨k+4,by omega,singleDigit f k⟩
  | two a =>
    cases a
    · exact ⟨k+4,by omega,zeroDigit f k [true]⟩
    · have h := join0 (carryEnd f k) (nilDigit f (k+3))
      refine ⟨5+(k+3+4),by omega,?_⟩
      rw [show k+3+1=k+4 by omega,carry_zeros] at h
      simpa only [Word.bits, Word.inc] using h
  | cons a b w ih =>
    cases a
    · exact ⟨k+4,by omega,zeroDigit f k (b::false::w.bits)⟩
    · cases b
      · exact ⟨k+4,by omega,oneDigit f k (false::w.bits)⟩
      · obtain ⟨t,ht,hr⟩ := ih (k+3)
        refine ⟨5+t,by omega,?_⟩
        have h := join0 (carry f k w.bits) hr
        rw [show k+3+1=k+4 by omega,carry_zeros] at h
        simpa only [Word.bits,Word.inc] using h

def rootB (w : Word) : Z0 := F (false::false::false::w.bits) []
def rootD (w : Word) : Z0 := F (false::false::w.bits) []

theorem rootB_entry (w : Word) : run0 (table 4) 7 (rootB w) = some (E w.bits (ray 2)) := rfl
theorem rootC_entry (w : Word) : run0 (table 8) 3 (rootB w) = some (E w.bits (ray 2)) := rfl
theorem rootD_entry (w : Word) : run0 (table 12) 2 (rootD w) = some (E w.bits (ray 1)) := rfl
theorem rootB_seed : run0 (table 4) 10 ⟨0,[],[]⟩ = some (rootB .one) := rfl
theorem rootC_seed : run0 (table 8) 10 ⟨0,[],[]⟩ = some (rootB .one) := rfl
theorem rootD_seed : run0 (table 12) 10 ⟨0,[],[]⟩ = some (rootD (.two false)) := rfl

theorem rootB_progress (w : Word) : ∃ t, 0<t ∧ run0 (table 4) t (rootB w) = some (rootB w.inc) := by
  obtain ⟨t,ht,hr⟩ := increment 4 w 1
  exact ⟨7+t,by omega,join0 (rootB_entry w) hr⟩

theorem rootC_progress (w : Word) : ∃ t, 0<t ∧ run0 (table 8) t (rootB w) = some (rootB w.inc) := by
  obtain ⟨t,ht,hr⟩ := increment 8 w 1
  exact ⟨3+t,by omega,join0 (rootC_entry w) hr⟩

theorem rootD_progress (w : Word) : ∃ t, 0<t ∧ run0 (table 12) t (rootD w) = some (rootD w.inc) := by
  obtain ⟨t,ht,hr⟩ := increment 12 w 0
  exact ⟨2+t,by omega,join0 (rootD_entry w) hr⟩

theorem live (f : Nat) (root : Word → Z0) (w : Word)
    (seed : run0 (table f) 10 ⟨0,[],[]⟩ = some (root w))
    (progress : ∀ w, ∃ t, 0<t ∧ run0 (table f) t (root w) = some (root w.inc))
    (n : Nat) : ∃ t w, n≤t ∧ run0 (table f) t ⟨0,[],[]⟩ = some (root w) := by
  induction n with
  | zero => exact ⟨10,w,by omega,seed⟩
  | succ n ih =>
    obtain ⟨t,w,ht,h⟩ := ih
    obtain ⟨dt,hdt,hp⟩ := progress w
    exact ⟨t+dt,w.inc,by omega,join0 h hp⟩

theorem never_of_live (f : Nat) (root : Word → Z0) (w : Word)
    (seed : run0 (table f) 10 ⟨0,[],[]⟩ = some (root w))
    (progress : ∀ w, ∃ t, 0<t ∧ run0 (table f) t (root w) = some (root w.inc))
    (m : Machine) (hm : compatible (table f) m) : NeverHalts m := by
  intro n
  obtain ⟨t,w,ht,hr⟩ := live f root w seed progress n
  have hz : (BB6Coverage.Agent50Zipper.zrun (table f) t start).map project = some (root w) :=
    (run_project (table f) t start).trans hr
  cases h : BB6Coverage.Agent50Zipper.zrun (table f) t start with
  | none => simp [h] at hz
  | some a =>
    have H := BB6Coverage.Agent50Zipper.zrun_sound (table f) m hm t start a h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl

namespace M363
def table := BB6.Agent34E0Counter.table 4
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_live 4 rootB .one rootB_seed rootB_progress m hm
end M363
namespace M367
def table := BB6.Agent34E0Counter.table 8
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_live 8 rootB .one rootC_seed rootC_progress m hm
end M367
namespace M371
def table := BB6.Agent34E0Counter.table 12
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_live 12 rootD (.two false) rootD_seed rootD_progress m hm
end M371

#print axioms increment
#print axioms M363.never
#print axioms M367.never
#print axioms M371.never
end BB6.Agent34E0Counter
