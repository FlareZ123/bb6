import FARCheck
import SweepPumping
import Agent46CanonicalCut
namespace BB6.Agent2Raw132LC6465
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
set_option maxRecDepth 20000
set_option maxHeartbeats 0
inductive Variant | v6465 | v6473 | v6477
def table (v : Variant) := FAR.fromCodes [7,24,11,match v with | .v6465 => 14 | _ => 21,13,18,17,23,10,2,16,match v with | .v6473 => 5 | _ => 21]
def O (n : Nat) := List.replicate n true
def Z (n : Nat) := List.replicate n false
def C (l r : List Bool) : Z0 := ⟨2,l,r⟩
def F (l r : List Bool) : Z0 := ⟨5,l,r⟩
def hub (w : List Bool) : Z0 := F (false::false::w) []
def extra : Variant → Nat | .v6465 => 2 | _ => 0
def Good : List Bool → Prop
| [] => True
| [_] => True
| _::b::cs => (b = true → cs.headD false = false) ∧ Good cs

theorem goodFlip (w : List Bool) : Good (false::w) ↔ Good (true::w) := by cases w <;> rfl
theorem goodZeroPair (w : List Bool) (h : Good w) : Good (false::false::w) := ⟨by intro h; contradiction,h⟩
theorem goodZeros (n : Nat) (w : List Bool) (h : Good w) : Good (Z (2*n)++w) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega]
    exact goodZeroPair _ ih

theorem init (v : Variant) (w : List Bool) : run0 (table v) 2 (hub w) = some (C w [true,false]) := by cases v <;> rfl
theorem carryPair (v : Variant) (L R : List Bool) : run0 (table v) 2 (C (true::false::L) R) = some (C L (true::true::R)) := by cases v <;> rfl
theorem carrySingle (v : Variant) (R : List Bool) : run0 (table v) 2 (C [true] R) = some (C [] (true::true::R)) := by cases v <;> rfl
theorem rightPair (v : Variant) (L R : List Bool) : run0 (table v) 2 (F (true::L) (true::true::R)) = some (F (true::false::false::L) R) := by cases v <;> rfl
theorem rightEnd (v : Variant) (L : List Bool) : run0 (table v) 2 (F (true::L) [true,false]) = some (F (false::false::false::L) []) := by cases v <;> rfl
theorem zerosComm (n : Nat) (L : List Bool) : Z n ++ false::false::L = false::false::(Z n++L) := by
  induction n with
  | zero => rfl
  | succ n ih => change false::(Z n++false::false::L)=false::false::false::(Z n++L); rw [ih]
theorem rightSweep (v : Variant) (n : Nat) (L : List Bool) :
  run0 (table v) (2*n+2) (F (true::L) (O (2*n+1)++[false])) = some (F (false::false::false::(Z (2*n)++L)) []) := by
  induction n generalizing L with
  | zero => exact rightEnd v L
  | succ n ih =>
    have h := join0 (rightPair v L (O (2*n+1)++[false])) (ih (false::false::L))
    rw [zerosComm] at h
    rw [show 2*(n+1)+2=2+(2*n+2) by omega]
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,show 2*(n+1)=2*n+2 by omega]
    exact h

theorem zeroBase (v : Variant) (L : List Bool) : run0 (table v) (6+extra v) (C (false::L) [true,false]) = some (hub (true::L)) := by cases v <;> rfl
theorem zeroBaseEmpty (v : Variant) : run0 (table v) (6+extra v) (C [] [true,false]) = some (hub [true]) := by cases v <;> rfl
theorem zeroStart (v : Variant) (n : Nat) (L : List Bool) : run0 (table v) 2 (C (false::L) (O (2*(n+1)+1)++[false])) = some (F (true::true::false::L) (O (2*n+1)++[false])) := by cases v <;> rfl
theorem zeroStartEmpty (v : Variant) (n : Nat) : run0 (table v) 2 (C [] (O (2*(n+1)+1)++[false])) = some (F [true,true,false] (O (2*n+1)++[false])) := by cases v <;> rfl
theorem doubleStart (v : Variant) (n : Nat) (L : List Bool) : run0 (table v) (4+extra v) (C (true::true::false::L) (O (2*n+1)++[false])) = some (F (true::false::true::L) (O (2*n+1)++[false])) := by cases v <;> rfl
theorem doubleStartEmpty (v : Variant) (n : Nat) : run0 (table v) (4+extra v) (C [true,true] (O (2*n+1)++[false])) = some (F [true,false,true] (O (2*n+1)++[false])) := by cases v <;> rfl
theorem zeroComm (n : Nat) (L : List Bool) : Z n ++ false::L = false::(Z n++L) := by
  induction n with
  | zero => rfl
  | succ n ih => change false::(Z n++false::L)=false::false::(Z n++L); rw [ih]

def Finish (v : Variant) (w : List Bool) (k : Nat) : Prop :=
  ∃ t w', Good w' ∧ run0 (table v) t (C w (O (2*k+1)++[false])) = some (hub w')

theorem finishZero (v : Variant) (w : List Bool) (h : Good (false::w)) (k : Nat) : Finish v (false::w) k := by
  cases k with
  | zero => exact ⟨_,_,(goodFlip w).mp h,zeroBase v w⟩
  | succ k =>
    have g := join0 (zeroStart v k w) (rightSweep v k (true::false::w))
    have hg : Good (false::true::false::w) := ⟨by simp,h⟩
    have hg' := goodZeros k (false::true::false::w) hg
    have e : Z (2*k) ++ false::true::false::w = false::(Z (2*k)++true::false::w) := by
      exact zeroComm (2*k) (true::false::w)
    rw [e] at hg'
    exact ⟨_,_,hg',g⟩

theorem finishEmpty (v : Variant) (k : Nat) : Finish v [] k := by
  cases k with
  | zero => exact ⟨6+extra v,[true],by trivial,zeroBaseEmpty v⟩
  | succ k =>
    have g := join0 (zeroStartEmpty v k) (rightSweep v k [true,false])
    have hg := goodZeros k [false,true,false] (by simp [Good])
    have e : Z (2*k) ++ [false,true,false] = false::(Z (2*k)++[true,false]) := by
      exact zeroComm (2*k) [true,false]
    rw [e] at hg
    exact ⟨_,_,hg,g⟩

theorem finishDouble (v : Variant) (w : List Bool) (h : Good (false::w)) (k : Nat) : Finish v (true::true::false::w) k := by
  have g := join0 (doubleStart v k w) (rightSweep v k (false::true::w))
  have hg := goodZeros (k+1) (true::w) ((goodFlip w).mp h)
  have e : Z (2*(k+1))++true::w = false::(Z (2*k)++false::true::w) := by
    rw [show 2*(k+1)=2*k+2 by omega]
    change false::false::(Z (2*k)++_)=false::(Z (2*k)++false::_)
    rw [zeroComm]
  rw [e] at hg
  exact ⟨_,_,hg,g⟩

theorem finishDoubleEmpty (v : Variant) (k : Nat) : Finish v [true,true] k := by
  have g := join0 (doubleStartEmpty v k) (rightSweep v k [false,true])
  have hg := goodZeros (k+1) [true] (by trivial)
  have e : Z (2*(k+1))++[true] = false::(Z (2*k)++[false,true]) := by
    rw [show 2*(k+1)=2*k+2 by omega]
    change false::false::(Z (2*k)++_)=false::(Z (2*k)++false::_)
    rw [zeroComm]
  rw [e] at hg
  exact ⟨_,_,hg,g⟩
theorem finishAll (v : Variant) (w : List Bool) (h : Good w) (k : Nat) : Finish v w k := by
  cases w with
  | nil => exact finishEmpty v k
  | cons b w =>
    cases b with
    | false => exact finishZero v w h k
    | true =>
      cases w with
      | nil =>
        obtain ⟨t,w',hw',hr⟩ := finishEmpty v (k+1)
        rw [show 2*(k+1)+1=2*k+1+2 by omega] at hr
        exact ⟨_,_,hw',join0 (carrySingle v (O (2*k+1)++[false])) hr⟩
      | cons a w =>
        cases a with
        | false =>
          obtain ⟨t,w',hw',hr⟩ := finishAll v w h.2 (k+1)
          rw [show 2*(k+1)+1=2*k+1+2 by omega] at hr
          exact ⟨_,_,hw',join0 (carryPair v w (O (2*k+1)++[false])) hr⟩
        | true =>
          cases w with
          | nil => exact finishDoubleEmpty v k
          | cons a w =>
            have ha : a = false := h.1 rfl
            subst a
            exact finishDouble v w h.2 k
termination_by w.length

def GoodWord := {w : List Bool // Good w}
theorem nextExists (v : Variant) (w : GoodWord) : ∃ z : GoodWord, ∃ t : Nat, 0<t ∧ run0 (table v) t (hub w.val) = some (hub z.val) := by
  obtain ⟨t,w',hw',hr⟩ := finishAll v w.val w.property 0
  exact ⟨⟨w',hw'⟩,2+t,by omega,join0 (init v w.val) hr⟩
noncomputable def next (v : Variant) (w : GoodWord) := Classical.choose (nextExists v w)
noncomputable def nextCost (v : Variant) (w : GoodWord) := Classical.choose (Classical.choose_spec (nextExists v w))
theorem next_spec (v : Variant) (w : GoodWord) : 0 < nextCost v w ∧ run0 (table v) (nextCost v w) (hub w.val) = some (hub (next v w).val) := Classical.choose_spec (Classical.choose_spec (nextExists v w))
def seed : GoodWord := ⟨[true,false,true,true],by simp [Good]⟩
noncomputable def words (v : Variant) : Nat → GoodWord | 0 => seed | n+1 => next v (words v n)
noncomputable def family (v : Variant) (n : Nat) := hub (words v n).val
noncomputable def cost (v : Variant) (n : Nat) := nextCost v (words v n)
def entry : Variant → Nat | .v6465 => 13 | _ => 11
theorem first (v : Variant) : run0 (table v) (entry v) ⟨0,[],[]⟩ = some (family v 0) := by cases v <;> rfl
theorem growth (v : Variant) (n : Nat) : run0 (table v) (cost v n) (family v n) = some (family v (n+1)) := (next_spec v (words v n)).2
theorem positive (v : Variant) (n : Nat) : 0 < cost v n := (next_spec v (words v n)).1
theorem cover (v : Variant) (B : Nat) : Cover (WeightedBound B) (table v) := by
  apply Cover.leaf
  intro m hm
  exact weighted_of_never B m (never_of_growth (table v) (family v) (entry v) (cost v) (first v) (positive v) (growth v) m hm)
theorem cover6465 (B : Nat) : Cover (WeightedBound B) (table .v6465) := cover .v6465 B
theorem cover6473 (B : Nat) : Cover (WeightedBound B) (table .v6473) := cover .v6473 B
theorem cover6477 (B : Nat) : Cover (WeightedBound B) (table .v6477) := cover .v6477 B
#print axioms cover
end BB6.Agent2Raw132LC6465
