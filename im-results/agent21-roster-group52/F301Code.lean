import F301Phase

namespace BB6.Agent21F301
open BB6.RosterMerge

inductive LeftToken where
  | A | C | B | D | S
  deriving DecidableEq, Repr
open LeftToken

def leftBits : LeftToken → List Bool
  | A => [false,false]
  | C => [false,true]
  | B => [true,false,false]
  | D => [true,false,true]
  | S => [true,true]

def encodeLeft : List LeftToken → List Bool
  | [] => []
  | a::w => leftBits a ++ encodeLeft w

/-- Prepending a one passes through S tokens, changing only the first
    non-S token. An implicit A token is read at the blank boundary. -/
def carryLeft : List LeftToken → List LeftToken
  | [] => [B]
  | S::w => S :: carryLeft w
  | A::w => B::w
  | C::w => D::w
  | B::w => S::A::w
  | D::w => S::C::w

def blankCarry : List LeftToken → List Bool
  | [] => [false,false]
  | S::w => blankCarry w
  | _ => []

theorem carryLeft_exact_code301 (w : List LeftToken) :
    encodeLeft (carryLeft w) = true :: (encodeLeft w ++ blankCarry w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [carryLeft,encodeLeft,leftBits,blankCarry,ih]

theorem encodeLeft_append (u v : List LeftToken) :
    encodeLeft (u++v) = encodeLeft u ++ encodeLeft v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [encodeLeft,ih]

theorem encodeLeft_replicateA (n : Nat) :
    encodeLeft (List.replicate n A) = List.replicate (2*n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,encodeLeft,ih,leftBits]
    rw [show 2*(n+1) = (2*n+1)+1 by omega, List.replicate_succ,List.replicate_succ]
    rfl

/-- E/H pushes an odd number of zeros followed by one. This is a completely
    aligned token push, for arbitrary sweep length. -/
theorem push_odd_code301 (n : Nat) (w : List LeftToken) :
    encodeLeft (List.replicate n A ++ C::w) =
      List.replicate (2*n+1) false ++ true :: encodeLeft w := by
  rw [encodeLeft_append,encodeLeft_replicateA,encodeLeft,leftBits]
  rw [← List.replicate_append_replicate (n := 2*n) (m := 1) (a := false)]
  simp

/-- E/H pushes an even number of zeros followed by one. Only the one
    requires carry; the extra bits, if any, are blank padding. -/
theorem push_even_code301 (n : Nat) (w : List LeftToken) :
    encodeLeft (List.replicate n A ++ carryLeft w) =
      List.replicate (2*n) false ++ true :: (encodeLeft w ++ blankCarry w) := by
  rw [encodeLeft_append,encodeLeft_replicateA,carryLeft_exact_code301]

/-- All F pushes with odd sweep length at least three. -/
theorem f_odd_code301 (n : Nat) (w : List LeftToken) :
    encodeLeft (B::(List.replicate n A ++ C::w)) =
      true :: (List.replicate (2*n+3) false ++ true :: encodeLeft w) := by
  rw [encodeLeft,push_odd_code301,leftBits]
  rw [show 2*n+3 = (2*n+1+1)+1 by omega,List.replicate_succ,List.replicate_succ]
  rfl

/-- All F pushes with positive even sweep length. -/
theorem f_even_code301 (n : Nat) (w : List LeftToken) :
    encodeLeft (B::(List.replicate n A ++ carryLeft w)) =
      true :: (List.replicate (2*n+2) false ++ true :: (encodeLeft w ++ blankCarry w)) := by
  rw [encodeLeft,push_even_code301,leftBits]
  rw [show 2*n+2 = (2*n+1)+1 by omega,List.replicate_succ,List.replicate_succ]
  rfl

/-- A one-step token pop has the exact primitive clock and right stack update. -/
def tokenClock : LeftToken → Nat
  | A | C => 2
  | B | D => 7
  | S => 8

def tokenContinues : LeftToken → Bool
  | C | D => true
  | _ => false

def tokenRight (a : LeftToken) (t : List Bool) : List Bool :=
  match a with
  | A | C => false::true::t
  | B | D => push false (push false (push false t))
  | S => push false (push false t)

theorem pop_exact_code301 (a : LeftToken) (w : List LeftToken) (t : List Bool) :
    runR machine (tokenClock a) (phaseCfg true (encodeLeft (a::w)) t) =
      phaseCfg (tokenContinues a) (encodeLeft w) (tokenRight a t) := by
  cases a
  · exact phaseA _ _ rfl
  · exact phaseA _ _ rfl
  · exact phaseC _ _ rfl rfl
  · exact phaseC _ _ rfl rfl
  · exact phaseD _ _ rfl rfl

theorem clearPush_nonempty (k : Nat) (l : List Bool) (h : l ≠ []) :
    clearPush k l = List.replicate k false ++ l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [clearPush, show push false l = false::l by simp [push,h], ih _ (by simp)]
    change List.replicate k false ++ ([false] ++ l) = _
    rw [← List.append_assoc, ← show List.replicate 1 false = [false] from rfl,
      List.replicate_append_replicate]

/-- Relate the unbounded B sweep directly to the token push identities. -/
theorem sweep_push_exact_code301 (k : Nat) (w : List LeftToken) :
    clearPush k (push true (encodeLeft w)) = List.replicate k false ++ true :: encodeLeft w := by
  rw [show push true (encodeLeft w) = true :: encodeLeft w by simp [push]]
  exact clearPush_nonempty _ _ (by simp)

/-- The complete sweep and E/H push for odd k has no carry or padding. -/
theorem sweep_odd_code301 (n : Nat) (w : List LeftToken) :
    clearPush (2*n+1) (push true (encodeLeft w)) =
      encodeLeft (List.replicate n A ++ C::w) := by
  rw [sweep_push_exact_code301,push_odd_code301]

/-- The even k sweep needs at most two trailing blank bits in its code. -/
theorem sweep_even_code301 (n : Nat) (w : List LeftToken) :
    encodeLeft (List.replicate n A ++ carryLeft w) =
      clearPush (2*n) (push true (encodeLeft w)) ++ blankCarry w := by
  rw [sweep_push_exact_code301,push_even_code301,List.append_assoc]
  rfl

#print axioms carryLeft_exact_code301
#print axioms push_odd_code301
#print axioms push_even_code301
#print axioms f_odd_code301
#print axioms f_even_code301
#print axioms pop_exact_code301
#print axioms sweep_push_exact_code301
#print axioms sweep_odd_code301
#print axioms sweep_even_code301
end BB6.Agent21F301
