import SweepPumping
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent32Raw30ZeroREZeroLDCounter
open BB6Coverage BB6Coverage.Agent31Pump

/-- Three F1-hole variants, including E0 redirected to F0 instead of D0. -/
inductive Variant where
  | right | left | redirected

def e0Next : Variant → Fin 6
  | .redirected => 5
  | _ => 3

def entryCost : Variant → Nat
  | .right => 3
  | _ => 1

def extraCost : Variant → Nat
  | .right => 2
  | _ => 0
def table (v : Variant) : PartialMachine := fun s => match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 0,true => some (some ⟨true,false,5⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨true,false,3⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨false,true,4⟩)
  | 3,false => some (some ⟨true,false,1⟩)
  | 3,true => some (some ⟨false,false,0⟩)
  | 4,false => some (some ⟨false,false,e0Next v⟩)
  | 4,true => some (some ⟨false,true,2⟩)
  | 5,false => match v with
    | .right => some (some ⟨false,true,1⟩)
    | _ => some (some ⟨true,false,1⟩)
  | _,_ => none

def O : List Bool := [true,true]
def Z : List Bool := [false,false]
def pad (b : Bool) : List Bool := if b then [false] else []
def padAfter (n : Nat) (b : Bool) : Bool := if n=0 then b else true

theorem padAfter_true (n : Nat) : padAfter n true = true := by
  cases n <;> rfl

theorem rep_push (P : List Bool) (n : Nat) (L : List Bool) :
    rep P n ++ (P ++ L) = rep P (n+1) ++ L := by
  calc
    _ = (rep P n ++ P) ++ L := (List.append_assoc ..).symm
    _ = (P ++ rep P n) ++ L := by rw [rep_snoc]
    _ = _ := rfl

theorem bit_slide (b : Bool) (n : Nat) (R : List Bool) :
    b :: (rep [b,b] n ++ R) = rep [b,b] n ++ (b :: R) := by
  have h := congrArg (fun l : List Bool => l ++ R) (rotate b [b] n)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem one_slide (n : Nat) (R : List Bool) :
    true :: (rep O n ++ R) = rep O n ++ (true :: R) :=
  bit_slide true n R

theorem zero_slide (n : Nat) (R : List Bool) :
    false :: (rep Z n ++ R) = rep Z n ++ (false :: R) :=
  bit_slide false n R

/-- View the current symbol as the first entry on the right, with an explicit
    current zero when the right stack is empty. -/
def view (q : Fin 6) (L R : List Bool) : Z0 :=
  ⟨q,R.headD false :: L,R.tail⟩

/-- C/E clears exactly n pairs of ones, preserving both arbitrary tails. -/
theorem scan (v : Variant) (n : Nat) (L R : List Bool) :
    run0 (table v) (2*n) (view 2 L (rep O n ++ R)) =
      some (view 2 (rep Z n ++ L) R) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h1 : run0 (table v) 2 (view 2 L (rep O (n+1) ++ R)) =
        some (view 2 (Z++L) (rep O n ++ R)) := by rfl
    have H := join0 h1 (ih (Z++L))
    rw [rep_push] at H
    rw [show 2*(n+1)=2+2*n by omega]
    exact H

/-- B0 sets the next binary digit, resets all lower pairs, and returns to
    the least significant digit. The boundary zero may initially be implicit. -/
theorem reset (v : Variant) (n : Nat) (L : List Bool) (b : Bool) :
    run0 (table v) (2*n+4)
      ⟨1,false::L,rep O n ++ (true::pad b)⟩ =
      some ⟨1,rep Z n ++ (true::L),[true,false]⟩ := by
  have h1 : run0 (table v) 1 ⟨1,false::L,rep O n ++ (true::pad b)⟩ =
      some (view 2 (true::L) (rep O n ++ (true::pad b))) := rfl
  have h2 := scan v n (true::L) (true::pad b)
  have h3 : run0 (table v) 3 (view 2 (rep Z n ++ (true::L)) (true::pad b)) =
      some ⟨1,rep Z n ++ (true::L),[true,false]⟩ := by cases b <;> cases v <;> rfl
  have H := join0 (join0 h1 h2) h3
  simpa only [show 1+2*n+3=2*n+4 by omega] using H

def carryCost : Nat → Nat
  | 0 => 0
  | n+1 => carryCost n + (2*n+4) + carryCost n + 2

/-- The entire binary carry through n initially zero pairs, not a simulation
    up to a fixed n. Every step touches only assigned transitions. -/
theorem carry (v : Variant) (n : Nat) (L : List Bool) (b : Bool) :
    run0 (table v) (carryCost n) ⟨1,rep Z n ++ L,true::pad b⟩ =
      some ⟨1,L,rep O n ++ (true::pad (padAfter n b))⟩ := by
  induction n generalizing L b with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (false::false::L) b
    have h1' : run0 (table v) (carryCost n)
        ⟨1,rep Z (n+1) ++ L,true::pad b⟩ =
        some ⟨1,false::false::L,rep O n ++ (true::pad (padAfter n b))⟩ := by
      simpa only [show false::false::L=Z++L by rfl,rep_push] using h1
    have h2 := reset v n (false::L) (padAfter n b)
    have h3 := ih (true::false::L) true
    rw [padAfter_true] at h3
    have h4 : run0 (table v) 2
        ⟨1,true::false::L,rep O n ++ [true,false]⟩ =
        some ⟨1,L,rep O (n+1) ++ [true,false]⟩ := rfl
    exact join0 (join0 (join0 h1' h2) h3) h4

theorem exitCarry (v : Variant) (n : Nat) (L : List Bool) :
    run0 (table v) 2 ⟨1,true::true::L,rep O n ++ [true,false]⟩ =
      some ⟨0,L,false::(rep O (n+1) ++ [false])⟩ := by
  have h : run0 (table v) 2 ⟨1,true::true::L,rep O n ++ [true,false]⟩ =
      some ⟨0,L,false::true::(rep O n ++ [true,false])⟩ := rfl
  rw [one_slide n [true,false]] at h
  have he : rep O n ++ (true::[true,false]) = rep O (n+1) ++ [false] :=
    rep_push O n [false]
  rw [he] at h
  exact h

def oddCost (n : Nat) : Nat := 2+2*n+3+carryCost n+2
def evenCost (n : Nat) : Nat := 2+2*n+2+carryCost n+(2*n+4)+carryCost n+2

/-- Odd length: A moves one cell left and restores a unary run of even length. -/
theorem odd (v : Variant) (n : Nat) (L : List Bool) :
    run0 (table v) (oddCost n)
      ⟨0,false::L,false::true::(rep O n ++ [false])⟩ =
      some ⟨0,L,false::(rep O (n+1) ++ [false])⟩ := by
  rw [one_slide n [false]]
  have h1 : run0 (table v) 2 ⟨0,false::L,false::(rep O n ++ [true,false])⟩ =
      some (view 2 (true::true::L) (rep O n ++ [true,false])) := rfl
  have h2 := scan v n (true::true::L) [true,false]
  have h3 : run0 (table v) 3
      (view 2 (rep Z n ++ (true::true::L)) [true,false]) =
      some ⟨1,rep Z n ++ (true::true::L),[true,false]⟩ := by cases v <;> rfl
  have h4 := carry v n (true::true::L) true
  rw [padAfter_true] at h4
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) (exitCarry v n L)

/-- Even length: A remains at the same cell, writes 1, and grows the right
    unary run by two. The newly visited right edge is initially implicit. -/
theorem even (v : Variant) (n : Nat) (L : List Bool) :
    run0 (table v) (evenCost n)
      ⟨0,false::L,false::(rep O n ++ [false])⟩ =
      some ⟨0,true::L,false::(rep O (n+1) ++ [false])⟩ := by
  have h1 : run0 (table v) 2 ⟨0,false::L,false::(rep O n ++ [false])⟩ =
      some (view 2 (true::true::L) (rep O n ++ [false])) := rfl
  have h2 := scan v n (true::true::L) [false]
  have h3 : run0 (table v) 2 (view 2 (rep Z n ++ (true::true::L)) [false]) =
      some ⟨1,false::(rep Z n ++ (true::true::L)),[true]⟩ := rfl
  rw [zero_slide n (true::true::L)] at h3
  have h4 := carry v n (false::true::true::L) false
  have h5 := reset v n (true::true::L) (padAfter n false)
  have h6 := carry v n (true::true::true::L) true
  rw [padAfter_true] at h6
  exact join0 (join0 (join0 (join0 (join0 (join0 h1 h2) h3) h4) h5) h6)
    (exitCarry v n (true::L))

/-- Binary digits, least significant first, separated by zero cells.
    Omit the final spacer, since the unused left ray is blank. -/
def digits : List Bool → List Bool
  | [] => []
  | b::bs => b :: (if bs.isEmpty then [] else false::digits bs)

def bump : List Bool → List Bool
  | [] => [true]
  | false::ds => true::ds
  | true::ds => false::bump ds

theorem bump_nonempty (ds : List Bool) : (bump ds).isEmpty = false := by
  cases ds with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem digits_prepend_false (ds : List Bool) :
    digits (false::bump ds) = Z ++ digits (bump ds) := by
  simp [digits,bump_nonempty,Z]

def leftR (k n : Nat) : List Bool :=
  rep O (k+1) ++ (false::(rep O (n+1) ++ [false]))

def incCost : List Bool → Nat → Nat
  | [],k => 1+2*(k+1)+2
  | false::_,k => 1+2*(k+1)+2
  | true::ds,k => 2+incCost ds (k+1)

/-- The first zero digit (explicit or implicit) ends the left carry.
    C/E clears its right marker run and D1 enters the odd A sweep. -/
theorem leftTurn (v : Variant) (l : List Bool) (h : l.headD false = false) (k n : Nat) :
    run0 (table v) (1+2*(k+1)+2) ⟨1,l,leftR k n⟩ =
      some ⟨0,false::(rep Z (k+1) ++ (true::l.tail)),
        false::true::(rep O n ++ [false])⟩ := by
  have h1 : run0 (table v) 1 ⟨1,l,leftR k n⟩ =
      some (view 2 (true::l.tail) (leftR k n)) := by
    cases l with
    | nil => rfl
    | cons b bs =>
      cases b with
      | false => rfl
      | true => contradiction
  have h2 := scan v (k+1) (true::l.tail) (false::(rep O (n+1) ++ [false]))
  have h3 : run0 (table v) 2
      (view 2 (rep Z (k+1) ++ (true::l.tail)) (false::(rep O (n+1) ++ [false]))) =
      some ⟨0,false::(rep Z (k+1) ++ (true::l.tail)),
        false::true::(rep O n ++ [false])⟩ := rfl
  exact join0 (join0 h1 h2) h3

/-- Unbounded increment on the left binary register. -/
theorem leftCarry (v : Variant) (ds : List Bool) (k n : Nat) :
    run0 (table v) (incCost ds k) ⟨1,digits ds,leftR k n⟩ =
      some ⟨0,false::(rep Z (k+1) ++ digits (bump ds)),
        false::true::(rep O n ++ [false])⟩ := by
  induction ds generalizing k with
  | nil => exact leftTurn v [] rfl k n
  | cons b ds ih =>
    cases b with
    | false =>
      exact leftTurn v (digits (false::ds)) rfl k n
    | true =>
      have h1 : run0 (table v) 2 ⟨1,digits (true::ds),leftR k n⟩ =
          some ⟨1,digits ds,leftR (k+1) n⟩ := by cases ds <;> rfl
      have H := join0 h1 (ih (k+1))
      simpa only [incCost,bump,digits_prepend_false,rep_push] using H

def edge (n : Nat) (ds : List Bool) : Z0 :=
  ⟨5,if ds.isEmpty then [] else false::digits ds,
    true::false::(rep O (n+1) ++ [false])⟩

theorem startCarry (v : Variant) (n : Nat) (ds : List Bool) :
    run0 (table v) (entryCost v) (edge n ds) =
      some ⟨1,digits ds,leftR 0 n⟩ := by cases ds <;> cases v <;> rfl

def epochCost (v : Variant) (n : Nat) (ds : List Bool) : Nat :=
  (entryCost v)+incCost ds 0+oddCost n+evenCost (n+1)+1

theorem epoch (v : Variant) (n : Nat) (ds : List Bool) :
    run0 (table v) (epochCost v n ds) (edge n ds) =
      some (edge (n+1) (bump ds)) := by
  have h1 := startCarry v n ds
  have h2 := leftCarry v ds 0 n
  have h3 := odd v n (false::false::digits (bump ds))
  have h4 := even v (n+1) (false::digits (bump ds))
  have h5 : run0 (table v) 1
      ⟨0,true::false::digits (bump ds),false::(rep O (n+2) ++ [false])⟩ =
      some (edge (n+1) (bump ds)) := by
    simp [edge,bump_nonempty,run0,step0,table,move0]
  exact join0 (join0 (join0 (join0 h1 h2) h3) h4) h5

theorem first (v : Variant) :
    run0 (table v) 11 ⟨0,[],[]⟩ = some (edge 0 []) := by cases v <;> rfl

def bits : Nat → List Bool
  | 0 => []
  | n+1 => bump (bits n)

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m :=
  never_of_growth (table v) (fun n => edge n (bits n)) 11
    (fun n => epochCost v n (bits n)) (first v)
    (by intro n; unfold epochCost; omega)
    (by intro n; exact epoch v n (bits n)) m hm

/-- Closed-form costs, stated without truncated subtraction. -/
theorem carryCost_exact (n : Nat) : carryCost n+2*n+8=8*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [carryCost,Nat.pow_succ]
    omega

theorem oddCost_exact (n : Nat) : oddCost n+1=8*2^n := by
  have h := carryCost_exact n
  unfold oddCost
  omega

theorem evenCost_exact (n : Nat) : evenCost n+6=16*2^n := by
  have h := carryCost_exact n
  unfold evenCost
  omega

def trailing : List Bool → Nat
  | true::ds => trailing ds+1
  | _ => 0

theorem incCost_exact (ds : List Bool) (k : Nat) :
    incCost ds k = 4*trailing ds+2*k+5 := by
  induction ds generalizing k with
  | nil => simp [incCost,trailing]; omega
  | cons b ds ih =>
    cases b with
    | false => simp [incCost,trailing]; omega
    | true =>
      simp only [incCost,trailing,ih]
      omega

theorem epochCost_exact (v : Variant) (n : Nat) (ds : List Bool) :
    epochCost v n ds = 40*2^n + 4*trailing ds + (extraCost v) := by
  have h1 := oddCost_exact n
  have h2 := evenCost_exact (n+1)
  have h3 := incCost_exact ds 0
  rw [Nat.pow_succ] at h2
  cases v <;> simp [epochCost,entryCost,extraCost] <;> omega

namespace V0
def table := BB6.Agent32Raw30ZeroREZeroLDCounter.table .right
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREZeroLDCounter.never .right m hm
end V0

namespace V1
def table := BB6.Agent32Raw30ZeroREZeroLDCounter.table .left
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREZeroLDCounter.never .left m hm
end V1

namespace V2
def table := BB6.Agent32Raw30ZeroREZeroLDCounter.table .redirected
theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  BB6.Agent32Raw30ZeroREZeroLDCounter.never .redirected m hm
end V2

#print axioms epoch
#print axioms epochCost_exact
#print axioms V0.never
#print axioms V1.never
#print axioms V2.never
end BB6.Agent32Raw30ZeroREZeroLDCounter
