import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent49.Box27D14V19Counter
open BB6Coverage BB6Coverage.Agent31Pump

/-!
Seven D14/D19 one-hole tables share a little-endian counter in alternating
three-bit digit positions. Each local transition below is checked for
arbitrary untouched tape tails, and the unbounded carry is by induction.
-/
inductive Variant
  | r05 | r06 | r07 | r10 | r11 | r14 | r16
  deriving DecidableEq, Repr

def table (v : Variant) : PartialMachine := fun (q,b) =>
  match v,q.val,b with
  | _, 0, false => some (some ⟨true,true,1⟩)
  | .r05, 0, true | .r06, 0, true | .r07, 0, true => some (some ⟨false,true,5⟩)
  | .r10, 0, true | .r11, 0, true | .r14, 0, true | .r16, 0, true => some (some ⟨true,true,5⟩)
  | _, 1, false => some (some ⟨true,false,2⟩)
  | .r05, 1, true | .r06, 1, true | .r07, 1, true | .r14, 1, true | .r16, 1, true => some (some ⟨true,true,0⟩)
  | .r10, 1, true | .r11, 1, true => some (some ⟨false,false,0⟩)
  | _, 2, false => some (some ⟨false,false,3⟩)
  | _, 2, true => some (some ⟨false,false,3⟩)
  | _, 3, false => some (some ⟨false,true,3⟩)
  | _, 3, true => some (some ⟨true,false,4⟩)
  | .r05, 4, false | .r06, 4, false | .r07, 4, false | .r10, 4, false | .r14, 4, false => some (some ⟨true,true,1⟩)
  | .r11, 4, false | .r16, 4, false => some (some ⟨false,false,5⟩)
  | _, 4, true => some (some ⟨false,false,2⟩)
  | .r05, 5, false => some (some ⟨true,false,0⟩)
  | .r06, 5, false => some (some ⟨true,false,3⟩)
  | .r07, 5, false => some (some ⟨true,false,4⟩)
  | .r10, 5, false | .r11, 5, false | .r14, 5, false | .r16, 5, false => some (some ⟨true,true,0⟩)
  | _,_,_ => none

def d0 : List Bool := [true,false,false]
def d1 : List Bool := [true,false,true]
def ones : List Bool := [true,true,true]
def zeros : List Bool := [false,false,false]

def enc : List Bool → List Bool
  | [] => d1
  | b::ds => (if b then d1 else d0) ++ enc ds

def front (ds : List Bool) : Z0 := ⟨4,zeros,enc ds⟩

inductive Good : List Bool → Prop
  | nil : Good []
  | singleton (b : Bool) : Good [b]
  | pair (b : Bool) (ds : List Bool) : Good ds → Good (b::false::ds)

def wide : Variant → Bool
  | .r11 | .r16 => true
  | _ => false

def tailWord (v : Variant) : List Bool := if wide v then [true,true,false] else [true,false,false]
def blankTail (v : Variant) : List Bool := (tailWord v).tail
def blankBit (v : Variant) : Bool := !wide v
def stack (v : Variant) (k : Nat) : List Bool := rep ones (2*k+1) ++ tailWord v

def entryCost : Variant → Nat
  | .r05 | .r06 | .r07 | .r14 => 18
  | .r10 | .r16 => 20
  | .r11 => 22

def lowCost : Variant → Nat
  | .r05 | .r06 | .r07 | .r14 => 12
  | .r10 | .r16 => 14
  | .r11 => 16

def enterCost : Variant → Nat
  | .r05 | .r06 | .r07 | .r14 => 3
  | .r10 | .r16 => 5
  | .r11 => 7

def pairCost : Variant → Nat
  | .r05 | .r07 => 8
  | .r06 | .r10 | .r11 => 10
  | .r14 | .r16 => 6

def stopCost : Variant → Nat
  | .r05 | .r07 => 11
  | .r06 | .r10 | .r11 => 13
  | .r14 | .r16 => 9

def sentinelCost : Variant → Nat
  | .r05 | .r07 => 13
  | .r06 => 17
  | .r10 | .r11 => 11
  | .r14 | .r16 => 9

def blankCost : Variant → Nat
  | .r05 | .r06 | .r07 | .r14 | .r16 => 5
  | .r10 | .r11 => 7

def blankNormCost : Variant → Nat
  | .r05 | .r06 | .r07 | .r14 => 12
  | .r10 => 14
  | .r11 | .r16 => 6

theorem first (v : Variant) :
    run0 (table v) (entryCost v) ⟨0,[],[]⟩ = some (front []) := by cases v <;> rfl

theorem lowAtom (v : Variant) (R : List Bool) :
    run0 (table v) (lowCost v) ⟨4,zeros,d0++R⟩ =
      some ⟨4,zeros,d1++R⟩ := by cases v <;> rfl

theorem enterAtom (v : Variant) (R : List Bool) :
    run0 (table v) (enterCost v) ⟨4,zeros,d1++R⟩ =
      some ⟨1,stack v 0,R⟩ := by cases v <;> rfl

theorem pairAtom (v : Variant) (L R : List Bool) :
    run0 (table v) (pairCost v) ⟨1,true::true::L,d0++d1++R⟩ =
      some ⟨1,ones++ones++true::true::L,R⟩ := by cases v <;> rfl

theorem stopAtom (v : Variant) (L R : List Bool) :
    run0 (table v) (stopCost v) ⟨1,true::true::L,d0++d0++R⟩ =
      some ⟨4,ones++true::true::L,d1++R⟩ := by cases v <;> rfl

theorem sentinelAtom (v : Variant) (L : List Bool) :
    run0 (table v) (sentinelCost v) ⟨1,true::true::L,d1⟩ =
      some ⟨4,ones++true::true::L,d1⟩ := by cases v <;> rfl

theorem blankAtom (v : Variant) (L : List Bool) :
    run0 (table v) (blankCost v) ⟨1,true::true::L,[]⟩ =
      some ⟨4,true::L,d1⟩ := by cases v <;> rfl

theorem unwindAtom (v : Variant) (L R : List Bool) :
    run0 (table v) 3 ⟨4,ones++L,R⟩ =
      some ⟨4,L,d0++R⟩ := by cases v <;> rfl

theorem normalize (v : Variant) (R : List Bool) :
    run0 (table v) 6 ⟨4,tailWord v,d0++R⟩ =
      some ⟨4,zeros,d0++R⟩ := by cases v <;> rfl

theorem normalizeBlank (v : Variant) (R : List Bool) :
    run0 (table v) (blankNormCost v) ⟨4,blankTail v,d0++R⟩ =
      some ⟨4,zeros,(if blankBit v then d1 else d0)++R⟩ := by cases v <;> rfl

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
    run0 (table v) (pairCost v) ⟨1,stack v k,d0++d1++R⟩ =
      some ⟨1,stack v (k+1),R⟩ := by
  rw [stack_succ]
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    pairAtom v (true::(rep [true,true,true] (2*k)++tailWord v)) R

theorem stopPair (v : Variant) (k : Nat) (R : List Bool) :
    run0 (table v) (stopCost v) ⟨1,stack v k,d0++d0++R⟩ =
      some ⟨4,rep ones (2*k+2)++tailWord v,d1++R⟩ := by
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    stopAtom v (true::(rep [true,true,true] (2*k)++tailWord v)) R

theorem stopSentinel (v : Variant) (k : Nat) :
    run0 (table v) (sentinelCost v) ⟨1,stack v k,d1⟩ =
      some ⟨4,rep ones (2*k+2)++tailWord v,d1⟩ := by
  unfold stack
  simpa only [rep,ones,List.append_assoc,List.cons_append,List.nil_append] using
    sentinelAtom v (true::(rep [true,true,true] (2*k)++tailWord v))

theorem one_comm (n : Nat) (L : List Bool) :
    true::(rep ones n++L) = rep ones n++true::L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true::true::true::(true::(rep ones n++L)) =
      true::true::true::(rep ones n++true::L)
    rw [ih]

theorem tailWord_eq (v : Variant) : tailWord v = true::blankTail v := by
  cases v <;> rfl

theorem stopBlank (v : Variant) (k : Nat) :
    run0 (table v) (blankCost v) ⟨1,stack v k,[]⟩ =
      some ⟨4,rep ones (2*k+1)++blankTail v,d1⟩ := by
  have hs : stack v k = true::(rep ones (2*k+1)++blankTail v) := by
    unfold stack
    rw [tailWord_eq v,one_comm]
  rw [hs]
  change run0 (table v) (blankCost v)
    ⟨1,true::true::true::true::(rep ones (2*k)++blankTail v),[]⟩ =
    some ⟨4,true::true::true::(rep ones (2*k)++blankTail v),d1⟩
  exact blankAtom v _

theorem finishBlank (v : Variant) (k : Nat) :
    ∃ t ds, 0<t ∧ Good ds ∧
      run0 (table v) t ⟨1,stack v k,[]⟩ = some (front ds) := by
  have h1 := stopBlank v k
  have h2 := unwind v (2*k+1) (blankTail v) d1
  have h3 := normalizeBlank v (rep d0 (2*k)++d1)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨blankCost v+3*(2*k+1)+blankNormCost v,blankBit v::pad k [],?_,good_bit_pad _ _,?_⟩
  · have hp : 0 < blankCost v := by cases v <;> decide
    omega
  · simpa only [front,enc,enc_pad,List.append_assoc] using H

theorem finishSentinel (v : Variant) (k : Nat) :
    ∃ t ds, 0<t ∧ Good ds ∧
      run0 (table v) t ⟨1,stack v k,d1⟩ = some (front ds) := by
  have h1 := stopSentinel v k
  have h2 := unwind v (2*k+2) (tailWord v) d1
  have h3 := normalize v (rep d0 (2*k+1)++d1)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨sentinelCost v+3*(2*k+2)+6,pad (k+1) [],by omega,pad_good _ _ Good.nil,?_⟩
  simpa only [front,enc_pad,enc,rep,List.append_assoc,show 2*(k+1)=2*k+2 by omega] using H

theorem finishStop (v : Variant) (k : Nat) (ds : List Bool) (hg : Good (true::ds)) :
    ∃ t ds', 0<t ∧ Good ds' ∧
      run0 (table v) t ⟨1,stack v k,d0++d0++enc ds⟩ = some (front ds') := by
  have h1 := stopPair v k (enc ds)
  have h2 := unwind v (2*k+2) (tailWord v) (d1++enc ds)
  have h3 := normalize v (rep d0 (2*k+1)++d1++enc ds)
  have H := join0 (join0 h1 h2) (by
    simpa only [rep,List.append_assoc] using h3)
  refine ⟨stopCost v+3*(2*k+2)+6,pad (k+1) (true::ds),by omega,pad_good _ _ hg,?_⟩
  simpa only [front,enc_pad,enc,rep,Bool.true_eq,ite_true,List.append_assoc,
    show 2*(k+1)=2*k+2 by omega] using H

theorem carry (v : Variant) (ds : List Bool) (h : Good ds) (k : Nat) :
    ∃ t ds', 0<t ∧ Good ds' ∧
      run0 (table v) t ⟨1,stack v k,d0++enc ds⟩ = some (front ds') := by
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
    exact ⟨enterCost v+t,ds',by omega,hg,join0 (enterAtom v []) hr⟩
  | singleton b =>
    cases b with
    | false => exact ⟨lowCost v,[true],by cases v <;> decide,Good.singleton true,lowAtom v d1⟩
    | true =>
      obtain ⟨t,ds',ht,hg,hr⟩ := finishSentinel v 0
      exact ⟨enterCost v+t,ds',by omega,hg,join0 (enterAtom v d1) hr⟩
  | pair b ds hg =>
    cases b with
    | false => exact ⟨lowCost v,true::false::ds,by cases v <;> decide,Good.pair true ds hg,lowAtom v (d0++enc ds)⟩
    | true =>
      obtain ⟨t,ds',ht,hg',hr⟩ := carry v ds hg 0
      exact ⟨enterCost v+t,ds',by omega,hg',join0 (enterAtom v (d0++enc ds)) hr⟩

theorem arbitrary (v : Variant) (n : Nat) :
    ∃ t ds, n≤t ∧ Good ds ∧ run0 (table v) t ⟨0,[],[]⟩ = some (front ds) := by
  induction n with
  | zero => exact ⟨entryCost v,[],by omega,Good.nil,first v⟩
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
end BB6.Agent49.Box27D14V19Counter
