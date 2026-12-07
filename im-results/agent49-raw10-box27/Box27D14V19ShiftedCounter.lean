import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27D14V19ShiftedCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-! Six F1-hole counters with a fixed initial three-cell digit. -/
inductive Variant
  | r03 | r04 | r08 | r09 | r12 | r13
  deriving DecidableEq, Repr

def table (v : Variant) : PartialMachine := fun (q,b) =>
  match v,q.val,b with
  | _, 0, false => some (some ⟨true,true,1⟩)
  | .r03, 0, true | .r04, 0, true => some (some ⟨false,true,5⟩)
  | .r08, 0, true | .r09, 0, true | .r12, 0, true | .r13, 0, true => some (some ⟨true,true,5⟩)
  | _, 1, false => some (some ⟨true,false,2⟩)
  | .r03, 1, true | .r04, 1, true | .r12, 1, true | .r13, 1, true => some (some ⟨true,true,0⟩)
  | .r08, 1, true | .r09, 1, true => some (some ⟨false,false,0⟩)
  | _, 2, false => some (some ⟨false,false,3⟩)
  | _, 2, true => some (some ⟨false,false,3⟩)
  | _, 3, false => some (some ⟨false,true,3⟩)
  | _, 3, true => some (some ⟨true,false,4⟩)
  | .r03, 4, false | .r08, 4, false | .r12, 4, false => some (some ⟨true,false,0⟩)
  | .r04, 4, false | .r09, 4, false | .r13, 4, false => some (some ⟨true,true,0⟩)
  | _, 4, true => some (some ⟨false,false,2⟩)
  | .r03, 5, false | .r04, 5, false => some (some ⟨true,false,0⟩)
  | .r08, 5, false | .r09, 5, false | .r12, 5, false | .r13, 5, false => some (some ⟨true,true,0⟩)
  | _,_,_ => none

def d0 : List Bool := [true,false,false]
def d1 : List Bool := [true,false,true]
def ones : List Bool := [true,true,true]
def zeros : List Bool := [false,false,false]

def enc : List Bool → List Bool
  | [] => d1
  | b::ds => (if b then d1 else d0) ++ enc ds

def front (ds : List Bool) : Z0 := ⟨4,zeros,d0++enc ds⟩

inductive Good : List Bool → Prop
  | nil : Good []
  | singleton (b : Bool) : Good [b]
  | pair (b : Bool) (ds : List Bool) : Good ds → Good (b::false::ds)

def left : Variant → Bool
  | .r03 | .r08 | .r12 => true
  | _ => false

def tailWord (v : Variant) : List Bool := if left v then [true,false] else [false,false]
def normTail (v : Variant) : List Bool := true::tailWord v
def stack (v : Variant) (k : Nat) : List Bool := rep ones (2*k+1)++tailWord v
def phase (v : Variant) (k : Nat) (R : List Bool) : Z0 := ⟨0,false::stack v k,R⟩

def entryCost : Variant → Nat
  | .r03 => 69
  | .r04 => 82
  | .r08 => 75
  | .r09 => 78
  | .r12 => 63
  | .r13 => 72

def enterCost : Variant → Nat
  | .r03 | .r08 => 7
  | .r04 | .r12 => 5
  | .r09 | .r13 => 3

def stopCost : Variant → Nat
  | .r08 | .r09 => 8
  | _ => 6

def pairCost : Variant → Nat
  | .r03 | .r04 => 8
  | .r08 | .r09 => 10
  | .r12 | .r13 => 6

def capCost : Variant → Nat
  | .r08 | .r09 => 12
  | _ => 8

def cap2Cost : Variant → Nat
  | .r12 | .r13 => 12
  | _ => 16

def capLowCost : Variant → Nat
  | .r03 => 28
  | .r04 | .r09 => 20
  | .r08 => 30
  | .r12 => 26
  | .r13 => 18

theorem first (v : Variant) :
    run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (front [true]) := by cases v <;> rfl

theorem enterAtom (v : Variant) (R : List Bool) :
    run0 (table v) (enterCost v) ⟨4,zeros,d0++R⟩ =
      some (phase v 0 R) := by cases v <;> rfl

theorem pairAtom (v : Variant) (L R : List Bool) :
    run0 (table v) (pairCost v) ⟨0,false::L,d1++d0++R⟩ =
      some ⟨0,false::(ones++ones++L),R⟩ := by cases v <;> rfl

theorem stopAtom (v : Variant) (L R : List Bool) :
    run0 (table v) (stopCost v) ⟨0,false::L,d0++R⟩ =
      some ⟨4,true::L,d1++R⟩ := by cases v <;> rfl

theorem capAtom (v : Variant) (L : List Bool) :
    run0 (table v) (capCost v) ⟨0,false::L,d1⟩ =
      some ⟨4,ones++L,d1⟩ := by cases v <;> rfl

theorem cap2Atom (v : Variant) (L : List Bool) :
    run0 (table v) (cap2Cost v) ⟨0,false::L,d1++d1⟩ =
      some ⟨4,ones++ones++true::L,d1⟩ := by cases v <;> rfl

theorem unwindAtom (v : Variant) (L R : List Bool) :
    run0 (table v) 3 ⟨4,ones++L,R⟩ =
      some ⟨4,L,d0++R⟩ := by cases v <;> rfl

theorem normalize (v : Variant) (R : List Bool) :
    run0 (table v) 6 ⟨4,normTail v,d0++R⟩ =
      some ⟨4,zeros,d0++R⟩ := by cases v <;> rfl

theorem capLowAtom (v : Variant) (R : List Bool) :
    run0 (table v) (capLowCost v) ⟨4,tailWord v,d0++d0++R⟩ =
      some ⟨4,zeros,d0++d1++R⟩ := by cases v <;> rfl

def pad : Nat → List Bool → List Bool
  | 0, ds => ds
  | k+1, ds => false::false::pad k ds

theorem pad_good (k : Nat) (ds : List Bool) (h : Good ds) : Good (pad k ds) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Good.pair false (pad k ds) ih

theorem enc_pad (k : Nat) (ds : List Bool) :
    enc (pad k ds) = rep d0 (2*k) ++ enc ds := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega]
    simp only [pad,enc,Bool.false_eq_true,ite_false,rep,List.append_assoc,ih]

theorem pad_zero_comm (k : Nat) (ds : List Bool) :
    false::pad k ds = pad k (false::ds) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pad,← ih]

theorem good_bit_pad (b : Bool) (k : Nat) : Good (b::pad k []) := by
  cases k with
  | zero => exact Good.singleton b
  | succ k =>
    apply Good.pair b
    rw [pad_zero_comm]
    exact pad_good k [false] (Good.singleton false)

theorem unwind (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (3*n) ⟨4,rep ones n++L,R⟩ =
      some ⟨4,L,rep d0 n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := unwindAtom v (rep ones n++L) R
    have h2 := ih (d0++R)
    have H := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep d0 n) d0 R,rep_snoc d0 n] using H

theorem stack_succ (v : Variant) (k : Nat) :
    stack v (k+1) = ones++ones++stack v k := by
  unfold stack
  rw [show 2*(k+1)+1=(2*k+1)+2 by omega]
  simp only [rep,List.append_assoc]


theorem pushPair (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (pairCost v) (phase v k (d1++d0++R)) =
      some (phase v (k+1) R) := by
  unfold phase
  rw [stack_succ]
  exact pairAtom v _ R

theorem one_comm (n : Nat) (L : List Bool) :
    true::(rep ones n++L) = rep ones n++true::L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::true::(true::(rep ones n++L)) =
      true::true::true::(rep ones n++true::L)
    rw [ih]


theorem stopZero (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (stopCost v) (phase v k (d0++R)) =
      some ⟨4,rep ones (2*k+1)++normTail v,d1++R⟩ := by
  unfold phase stack normTail
  rw [← one_comm]
  exact stopAtom v _ R

theorem stopCap (v : Variant) (k : Nat) :
    run0 (table v) (capCost v) (phase v k d1) =
      some ⟨4,rep ones (2*k+2)++tailWord v,d1⟩ := by
  unfold phase stack
  rw [show 2*k+2=2*k+1+1 by omega]
  simpa only [rep,List.append_assoc] using capAtom v (rep ones (2*k+1)++tailWord v)

theorem stopCap2 (v : Variant) (k : Nat) :
    run0 (table v) (cap2Cost v) (phase v k (d1++d1)) =
      some ⟨4,rep ones (2*k+3)++normTail v,d1⟩ := by
  unfold phase stack normTail
  rw [show 2*k+3=2*k+1+2 by omega]
  simp only [rep,List.append_assoc]
  rw [← one_comm]
  exact cap2Atom v _

theorem finishZero (v : Variant) (k : Nat) (ds : List Bool) (hg : Good (true::ds)) :
    ∃ t ds', 0<t ∧ Good ds' ∧
      run0 (table v) t (phase v k (d0++enc ds)) = some (front ds') := by
  have H1 := stopZero v k (enc ds)
  have H2 := unwind v (2*k+1) (normTail v) (d1++enc ds)
  have H3 := normalize v (rep d0 (2*k)++d1++enc ds)
  have H := join0 (join0 H1 H2) (by
    simpa only [rep,List.append_assoc] using H3)
  refine ⟨stopCost v+3*(2*k+1)+6,pad k (true::ds),by omega,pad_good _ _ hg,?_⟩
  simpa only [front,enc_pad,enc,Bool.true_eq,ite_true,rep,List.append_assoc] using H

theorem finishCap (v : Variant) (k : Nat) :
    ∃ t ds', 0<t ∧ Good ds' ∧
      run0 (table v) t (phase v k d1) = some (front ds') := by
  have H1 := stopCap v k
  have H2 := unwind v (2*k+2) (tailWord v) d1
  have H3 := capLowAtom v (rep d0 (2*k)++d1)
  have H := join0 (join0 H1 H2) (by
    simpa only [rep,List.append_assoc] using H3)
  refine ⟨capCost v+3*(2*k+2)+capLowCost v,true::pad k [],by omega,good_bit_pad _ _,?_⟩
  simpa only [front,enc,enc_pad,Bool.true_eq,ite_true,List.append_assoc] using H

theorem finishCap2 (v : Variant) (k : Nat) :
    ∃ t ds', 0<t ∧ Good ds' ∧
      run0 (table v) t (phase v k (d1++d1)) = some (front ds') := by
  have H1 := stopCap2 v k
  have H2 := unwind v (2*k+3) (normTail v) d1
  have H3 := normalize v (rep d0 (2*k+2)++d1)
  have H := join0 (join0 H1 H2) (by
    simpa only [rep,List.append_assoc] using H3)
  refine ⟨cap2Cost v+3*(2*k+3)+6,pad (k+1) [],by omega,pad_good _ _ Good.nil,?_⟩
  simpa only [front,enc_pad,enc,rep,List.append_assoc,show 2*(k+1)=2*k+2 by omega] using H

theorem carry (v : Variant) (ds : List Bool) (hg : Good ds) (k : Nat) :
    ∃ t ds', 0<t ∧ Good ds' ∧
      run0 (table v) t (phase v k (enc ds)) = some (front ds') := by
  induction hg generalizing k with
  | nil => exact finishCap v k
  | singleton b =>
    cases b with
    | false => exact finishZero v k [] (Good.singleton true)
    | true => exact finishCap2 v k
  | pair b ds hg ih =>
    cases b with
    | false => exact finishZero v k (false::ds) (Good.pair true ds hg)
    | true =>
      obtain ⟨t,ds',ht,hg',hr⟩ := ih (k+1)
      exact ⟨pairCost v+t,ds',by omega,hg',by
        simpa only [enc,Bool.true_eq,Bool.false_eq_true,ite_true,ite_false,List.append_assoc] using
          join0 (pushPair v k (enc ds)) hr⟩

theorem next (v : Variant) (ds : List Bool) (hg : Good ds) :
    ∃ t ds', 0<t ∧ Good ds' ∧ run0 (table v) t (front ds) = some (front ds') := by
  obtain ⟨t,ds',ht,hg',hr⟩ := carry v ds hg 0
  exact ⟨enterCost v+t,ds',by omega,hg',join0 (enterAtom v (enc ds)) hr⟩

theorem arbitrary (v : Variant) (n : Nat) :
    ∃ t ds, n≤t ∧ Good ds ∧ run0 (table v) t ⟨0,[],[]⟩ = some (front ds) := by
  induction n with
  | zero => exact ⟨entryCost v,[true],by omega,Good.singleton true,first v⟩
  | succ n ih =>
    obtain ⟨t,ds,ht,hg,hr⟩ := ih
    obtain ⟨a,ds',ha,hg',hs⟩ := next v ds hg
    exact ⟨t+a,ds',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper
theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  intro n
  obtain ⟨t,ds,ht,hg,hr⟩ := arbitrary v n
  have hz : (zrun (table v) t start).map project = some (front ds) :=
    (run_project (table v) t start).trans hr
  cases h : zrun (table v) t start with
  | none => simp [h] at hz
  | some z =>
    have H := zrun_sound (table v) m hm t start z h
    rw [start_embed] at H
    rw [show t=n+(t-n) by omega,run_append] at H
    cases he : run m n blank with
    | none => simp [he] at H
    | some c => rfl


#print axioms carry
#print axioms next
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D14V19ShiftedCounter
