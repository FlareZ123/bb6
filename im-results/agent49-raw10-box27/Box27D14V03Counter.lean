import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27D14V03Counter
open BB6Coverage BB6Coverage.Agent31Pump

/-!
Five original Box27 14/3 partial machines implement a counter in
three-bit digits 100 and 101 with sentinel 101. Only even-indexed
digits may be 101. All macros preserve arbitrary untouched tails.
The grammar is closed under positive-time returns, proving infinite
live execution for every completion of F1.
-/
inductive Variant
  | eLeft | aLeft | eRight | dLeft | bLeft
  deriving DecidableEq, Repr

def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨false,false,2⟩)
  | 1,false => some (some ⟨true,false,2⟩)
  | 1,true => some (some ⟨v != .bLeft,v != .bLeft,4⟩)
  | 2,_ => some (some ⟨false,false,3⟩)
  | 3,false => some (some ⟨false,true,3⟩)
  | 3,true => some (some ⟨true,false,0⟩)
  | 4,false => some (some ⟨true,true,1⟩)
  | 4,true => some (some ⟨v == .eRight || v == .bLeft,true,5⟩)
  | 5,false => some (some (match v with
      | .eLeft => ⟨true,false,4⟩
      | .aLeft => ⟨true,false,0⟩
      | .eRight | .bLeft => ⟨true,true,4⟩
      | .dLeft => ⟨true,false,3⟩))
  | _,_ => none

def d0 : List Bool := [true,false,false]
def d1 : List Bool := [true,false,true]
def ones : List Bool := [true,true,true]

def enc : List Bool → List Bool
  | [] => d1
  | b::ds => (if b then d1 else d0) ++ enc ds

def front (ds : List Bool) : Z0 := ⟨0,[false,false,false],enc ds⟩

inductive Good : List Bool → Prop
  | nil : Good []
  | singleton (b : Bool) : Good [b]
  | pair (b : Bool) (ds : List Bool) : Good ds → Good (b::false::ds)

def pairCost : Variant → Nat
  | .eLeft | .aLeft => 8
  | .eRight => 6
  | .dLeft | .bLeft => 10

def sentinelCost : Variant → Nat
  | .eLeft | .aLeft => 13
  | .eRight => 9
  | .dLeft => 17
  | .bLeft => 11

def entryCost (v : Variant) : Nat := if v == .bLeft then 20 else 18
def lowCost (v : Variant) : Nat := if v == .bLeft then 14 else 12
def enterCost (v : Variant) : Nat := if v == .bLeft then 5 else 3
def blankCost (v : Variant) : Nat := if v == .bLeft then 7 else 5

theorem first (v : Variant) : run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (front []) := by
  cases v <;> rfl

theorem low (v : Variant) (R : List Bool) :
    run0 (table v) (lowCost v) ⟨0,[false,false,false],d0++R⟩ =
      some ⟨0,[false,false,false],d1++R⟩ := by cases v <;> rfl

theorem enter (v : Variant) (R : List Bool) :
    run0 (table v) (enterCost v) ⟨0,[false,false,false],d1++R⟩ =
      some ⟨1,[true,true,true,true,false,false],R⟩ := by cases v <;> rfl

theorem pairAtom (v : Variant) (L R : List Bool) :
    run0 (table v) (pairCost v) ⟨1,true::true::L,d0++d1++R⟩ =
      some ⟨1,true::true::true::true::true::true::true::true::L,R⟩ := by
  cases v <;> rfl

theorem stopAtom (v : Variant) (L R : List Bool) :
    run0 (table v) (pairCost v + 3) ⟨1,true::true::L,d0++d0++R⟩ =
      some ⟨0,true::true::true::true::true::L,d1++R⟩ := by cases v <;> rfl

theorem blankAtom (v : Variant) (L : List Bool) :
    run0 (table v) (blankCost v) ⟨1,true::true::L,[]⟩ =
      some ⟨0,true::L,d1⟩ := by cases v <;> rfl

theorem sentinelAtom (v : Variant) (L : List Bool) :
    run0 (table v) (sentinelCost v) ⟨1,true::true::L,d1⟩ =
      some ⟨0,true::true::true::true::true::L,d1⟩ := by cases v <;> rfl

theorem unwindAtom (v : Variant) (L R : List Bool) :
    run0 (table v) 3 ⟨0,ones++L,R⟩ =
      some ⟨0,L,d0++R⟩ := by cases v <;> rfl

theorem norm2 (v : Variant) (R : List Bool) :
    run0 (table v) (lowCost v) ⟨0,[false,false],d0++R⟩ =
      some ⟨0,[false,false,false],d1++R⟩ := by cases v <;> rfl

theorem norm3 (v : Variant) (R : List Bool) :
    run0 (table v) 6 ⟨0,[true,false,false],d0++R⟩ =
      some ⟨0,[false,false,false],d0++R⟩ := by cases v <;> rfl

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

def stack (k : Nat) : List Bool :=
  rep ones (2*k+1) ++ [true,false,false]

theorem stack_succ (k : Nat) :
    stack (k+1) = ones++ones++stack k := by
  unfold stack
  rw [show 2*(k+1)+1=(2*k+1)+2 by omega]
  simp only [rep,List.append_assoc]

theorem unwind (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (3*n) ⟨0,rep ones n++L,R⟩ =
      some ⟨0,L,rep d0 n++R⟩ := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have h1 := unwindAtom v (rep ones n++L) R
    have h2 := ih (d0++R)
    have H := join0 h1 h2
    rw [Nat.mul_succ,Nat.add_comm (3*n) 3]
    simpa only [rep,List.append_assoc,← List.append_assoc (rep d0 n) d0 R,rep_snoc d0 n] using H

theorem pushPair (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (pairCost v) ⟨1,stack k,d0++d1++R⟩ =
      some ⟨1,stack (k+1),R⟩ := by
  rw [stack_succ]
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    pairAtom v (true::rep [true,true,true] (2*k)++[true,false,false]) R

theorem stopPair (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (pairCost v+3) ⟨1,stack k,d0++d0++R⟩ =
      some ⟨0,rep ones (2*k+2)++[true,false,false],d1++R⟩ := by
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    stopAtom v (true::rep [true,true,true] (2*k)++[true,false,false]) R

theorem one_comm (n : Nat) (L : List Bool) :
    true::(rep ones n++L) = rep ones n++true::L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::true::(true::(rep ones n++L)) =
      true::true::true::(rep ones n++true::L)
    rw [ih]

theorem stopBlank (v : Variant) (k : Nat) :
    run0 (table v) (blankCost v) ⟨1,stack k,[]⟩ =
      some ⟨0,rep ones (2*k+1)++[false,false],d1⟩ := by
  have hs : stack k = true::(rep ones (2*k+1)++[false,false]) :=
    (one_comm (2*k+1) [false,false]).symm
  rw [hs]
  change run0 (table v) (blankCost v)
    ⟨1,true::true::true::true::(rep ones (2*k)++[false,false]),[]⟩ =
    some ⟨0,true::true::true::(rep ones (2*k)++[false,false]),d1⟩
  exact blankAtom v _

theorem stopSentinel (v : Variant) (k : Nat) :
    run0 (table v) (sentinelCost v) ⟨1,stack k,d1⟩ =
      some ⟨0,rep ones (2*k+2)++[true,false,false],d1⟩ := by
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    sentinelAtom v (true::rep [true,true,true] (2*k)++[true,false,false])

theorem pad_zero_comm (k : Nat) (ds : List Bool) :
    false::pad k ds = pad k (false::ds) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pad,← ih]

theorem good_true_pad (k : Nat) : Good (true::pad k []) := by
  cases k with
  | zero => exact Good.singleton true
  | succ k =>
    apply Good.pair true
    rw [pad_zero_comm]
    exact pad_good k [false] (Good.singleton false)

theorem finishBlank (v : Variant) (k : Nat) :
    ∃ t ds, 0<t ∧ Good ds ∧
      run0 (table v) t ⟨1,stack k,[]⟩ = some (front ds) := by
  have h1 := stopBlank v k
  have h2 := unwind v (2*k+1) [false,false] d1
  have h3 := norm2 v (rep d0 (2*k)++d1)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨blankCost v+3*(2*k+1)+lowCost v,true::pad k [],by omega,good_true_pad k,?_⟩
  simpa only [front,enc,enc_pad,Bool.true_eq,ite_true,List.append_assoc] using H

theorem finishSentinel (v : Variant) (k : Nat) :
    ∃ t ds, 0<t ∧ Good ds ∧
      run0 (table v) t ⟨1,stack k,d1⟩ = some (front ds) := by
  have h1 := stopSentinel v k
  have h2 := unwind v (2*k+2) [true,false,false] d1
  have h3 := norm3 v (rep d0 (2*k+1)++d1)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨sentinelCost v+3*(2*k+2)+6,pad (k+1) [],by omega,pad_good _ _ Good.nil,?_⟩
  simpa only [front,enc_pad,enc,rep,List.append_assoc,show 2*(k+1)=2*k+2 by omega] using H

theorem finishStop (v : Variant) (k : Nat) (ds : List Bool) (hg : Good (true::ds)) :
    ∃ t ds', 0<t ∧ Good ds' ∧
      run0 (table v) t ⟨1,stack k,d0++d0++enc ds⟩ = some (front ds') := by
  have h1 := stopPair v k (enc ds)
  have h2 := unwind v (2*k+2) [true,false,false] (d1++enc ds)
  have h3 := norm3 v (rep d0 (2*k+1)++d1++enc ds)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨pairCost v+3+3*(2*k+2)+6,pad (k+1) (true::ds),by omega,
    pad_good _ _ hg,?_⟩
  simpa only [front,enc_pad,enc,rep,Bool.true_eq,ite_true,List.append_assoc,
    show 2*(k+1)=2*k+2 by omega] using H

theorem carry (v : Variant) (ds : List Bool) (h : Good ds) (k : Nat) :
    ∃ t ds', 0<t ∧ Good ds' ∧
      run0 (table v) t ⟨1,stack k,d0++enc ds⟩ = some (front ds') := by
  induction h generalizing k with
  | nil =>
    obtain ⟨t,ds',ht,hg,hr⟩ := finishBlank v (k+1)
    exact ⟨pairCost v+t,ds',by omega,hg,by
      simpa only [enc,List.append_nil] using join0 (pushPair v k []) hr⟩
  | singleton b =>
    cases b with
    | false => exact finishStop v k [] (Good.singleton true)
    | true =>
      obtain ⟨t,ds',ht,hg,hr⟩ := finishSentinel v (k+1)
      exact ⟨pairCost v+t,ds',by omega,hg,join0 (pushPair v k d1) hr⟩
  | pair b ds hg ih =>
    cases b with
    | false =>
      simpa only [enc,Bool.false_eq_true,ite_false,List.append_assoc] using
        finishStop v k (false::ds) (Good.pair true ds hg)
    | true =>
      obtain ⟨t,ds',ht,hg',hr⟩ := ih (k+1)
      exact ⟨pairCost v+t,ds',by omega,hg',by
        simpa only [enc,Bool.true_eq,Bool.false_eq_true,ite_true,ite_false,List.append_assoc] using
          join0 (pushPair v k (d0++enc ds)) hr⟩

theorem next (v : Variant) (ds : List Bool) (hg : Good ds) :
    ∃ t ds', 0<t ∧ Good ds' ∧ run0 (table v) t (front ds) = some (front ds') := by
  cases hg with
  | nil =>
    obtain ⟨t,ds',ht,hg,hr⟩ := finishBlank v 0
    exact ⟨enterCost v+t,ds',by omega,hg,join0 (enter v []) hr⟩
  | singleton b =>
    cases b with
    | false => exact ⟨lowCost v,[true],by cases v <;> decide,Good.singleton true,low v d1⟩
    | true =>
      obtain ⟨t,ds',ht,hg,hr⟩ := finishSentinel v 0
      exact ⟨enterCost v+t,ds',by omega,hg,join0 (enter v d1) hr⟩
  | pair b ds hg =>
    cases b with
    | false => exact ⟨lowCost v,true::false::ds,by cases v <;> decide,Good.pair true ds hg,low v (d0++enc ds)⟩
    | true =>
      obtain ⟨t,ds',ht,hg',hr⟩ := carry v ds hg 0
      exact ⟨enterCost v+t,ds',by omega,hg',join0 (enter v (d0++enc ds)) hr⟩

theorem arbitrary (v : Variant) (n : Nat) :
    ∃ t ds, n≤t ∧ Good ds ∧ run0 (table v) t ⟨0,[],[]⟩ = some (front ds) := by
  induction n with
  | zero => exact ⟨entryCost v,[],by omega,Good.nil,first v⟩
  | succ n ih =>
    obtain ⟨t,ds,ht,hg,hr⟩ := ih
    obtain ⟨a,ds',ha,hg',hs⟩ := next v ds hg
    exact ⟨t+a,ds',by omega,hg',join0 hr hs⟩

open BB6Coverage.Agent50Zipper

/-- No run of any compatible total machine reaches the undefined F1 transition. -/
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

#print axioms next
#print axioms arbitrary
#print axioms never
end BB6.Agent49.Box27D14V03Counter
