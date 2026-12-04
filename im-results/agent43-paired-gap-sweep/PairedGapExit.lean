import PairedGapSweep

set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

/-- Counted right exit, uniformly in the untouched opposite tail. -/
def RightExit (v : Variant) (q : Q) (W : List Bool) (n : Nat) (p : Q) (U : List Bool) : Prop :=
  ∀ R : List Bool, run v n (lc q W R) = some (rc p U R)

abbrev x : List Bool := [false,true]
abbrev j : List Bool := [true,false,true,false,true]
abbrev jOut : List Bool := [false,true,false,true,true]

theorem exit_B_nil (v : Variant) : RightExit v B [] 3 C x := by
  intro R
  rfl

theorem exit_B_short (v : Variant) : RightExit v B [true,false,true] 19 C jOut := by
  intro R
  cases v <;> rfl

theorem exit_B_xC (v : Variant) {W U : List Bool} {n : Nat}
    (h : RightExit v B W n C U) :
    RightExit v B (x ++ W) (n+4) C (x ++ U) := by
  intro R
  have h1 : run v 2 (lc B (x ++ W) R) = some (lc B W (x ++ R)) := by rfl
  have h2 := h (x ++ R)
  have h3 : run v 2 (rc C U (x ++ R)) = some (rc C (x ++ U) R) := by rfl
  have hs := chain v (chain v h1 h2) h3
  rw [show 2+n+2=n+4 by omega] at hs
  exact hs

theorem exit_B_jC (v : Variant) {W U : List Bool} {n : Nat}
    (h : RightExit v B W n C U) :
    RightExit v B (j ++ W) (n+20) C (jOut ++ U) := by
  intro R
  let revJ : List Bool := [false,false,true,true,false]
  have h1 : run v 5 (lc B (j ++ W) R) = some (lc B W (revJ ++ R)) := by rfl
  have h2 := h (revJ ++ R)
  have h3 : run v 15 (rc C U (revJ ++ R)) = some (rc C (jOut ++ U) R) := by rfl
  have hs := chain v (chain v h1 h2) h3
  rw [show 5+n+15=n+20 by omega] at hs
  exact hs

theorem exit_C_from_BC (v : Variant) {W U : List Bool} {n : Nat}
    (h : RightExit v B W n C U) :
    RightExit v C (true :: W) (n+2) A (true :: U) := by
  intro R
  have h1 : run v 1 (lc C (true :: W) R) = some (lc B W (false :: R)) := by rfl
  have h2 := h (false :: R)
  have h3 : run v 1 (rc C U (false :: R)) = some (rc A (true :: U) R) := by rfl
  have hs := chain v (chain v h1 h2) h3
  rw [show 1+n+1=n+2 by omega] at hs
  exact hs

theorem exit_B_alt (v : Variant) (k : Nat) :
    RightExit v B (xs k) (4*k+3) C (xs (k+1)) := by
  induction k with
  | zero => exact exit_B_nil v
  | succ k ih =>
    have h := exit_B_xC v ih
    change RightExit v B (xs (k+1)) (4*k+3+4) C (xs (k+2)) at h
    rw [show 4*k+3+4=4*(k+1)+3 by omega] at h
    exact h

theorem exit_C_alt (v : Variant) (k : Nat) :
    RightExit v C (true :: xs k) (4*k+5) A (true :: xs (k+1)) := by
  have h := exit_C_from_BC v (exit_B_alt v k)
  rw [show 4*k+3+2=4*k+5 by omega] at h
  exact h

/-- All words in (01|10101)*(epsilon|101), with exact transformed word
    and exact ordinary-step count. This admits arbitrarily many separators. -/
inductive LinearCode where
  | nil
  | last
  | alt (tail : LinearCode)
  | cross (tail : LinearCode)
deriving Repr

def LinearCode.input : LinearCode → List Bool
  | .nil => []
  | .last => [true,false,true]
  | .alt w => x ++ w.input
  | .cross w => j ++ w.input

def LinearCode.output : LinearCode → List Bool
  | .nil => x
  | .last => jOut
  | .alt w => x ++ w.output
  | .cross w => jOut ++ w.output

def LinearCode.cost : LinearCode → Nat
  | .nil => 3
  | .last => 19
  | .alt w => w.cost + 4
  | .cross w => w.cost + 20

theorem LinearCode.right_exit (v : Variant) (w : LinearCode) :
    RightExit v B w.input w.cost C w.output := by
  induction w with
  | nil => exact exit_B_nil v
  | last => exact exit_B_short v
  | alt w ih => exact exit_B_xC v ih
  | cross w ih => exact exit_B_jC v ih

theorem LinearCode.c_right_exit (v : Variant) (w : LinearCode) :
    RightExit v C (true :: w.input) (w.cost+2) A (true :: w.output) :=
  exit_C_from_BC v (w.right_exit v)

/-- Boundary-carry case: an inner A return is advanced to B. -/
theorem exit_B_xA (v : Variant) {W U : List Bool} {n : Nat}
    (h : RightExit v B W n A (true :: U)) :
    RightExit v B (x ++ W) (n+6) B (true :: false :: true :: U) := by
  intro R
  have h1 : run v 2 (lc B (x ++ W) R) = some (lc B W (x ++ R)) := by rfl
  have h2 := h (x ++ R)
  have h3 : run v 4 (rc A (true :: U) (x ++ R)) =
      some (rc B (true :: false :: true :: U) R) := by rfl
  have hs := chain v (chain v h1 h2) h3
  rw [show 2+n+4=n+6 by omega] at hs
  exact hs

/-- Boundary-carry case: an inner B return with pure alternating tail
    is advanced to A via two all-length alternating exits. -/
theorem exit_B_xB_alt (v : Variant) {W : List Bool} {n m : Nat}
    (h : RightExit v B W n B (true :: xs m)) :
    RightExit v B (x ++ W) (n+8*m+22) A (true :: xs (m+3)) := by
  intro R
  have h1 : run v 2 (lc B (x ++ W) R) = some (lc B W (x ++ R)) := by rfl
  have h2 := h (x ++ R)
  have h3 := exit_B_alt v (m+1) (true :: R)
  have h4 := exit_C_alt v (m+2) R
  change run v (4*(m+1)+3) (rc B (true :: xs m) (x ++ R)) =
    some (rc C (xs (m+2)) (true :: R)) at h3
  change run v (4*(m+2)+5) (rc C (xs (m+2)) (true :: R)) =
    some (rc A (true :: xs (m+3)) R) at h4
  have hs := chain v (chain v (chain v h1 h2) h3) h4
  rw [show 2+n+(4*(m+1)+3)+(4*(m+2)+5)=n+8*m+22 by omega] at hs
  exact hs

structure Carry where
  isA : Bool
  m : Nat
  cost : Nat
deriving Repr

def Carry.state (a : Carry) : Q := if a.isA then A else B

def Carry.next (a : Carry) : Carry :=
  if a.isA then ⟨false,a.m+1,a.cost+6⟩
  else ⟨true,a.m+3,a.cost+8*a.m+22⟩

def carry (v : Variant) : Nat → Carry
  | 0 => match v with
    | .RA => ⟨true,1,5⟩
    | .LB => ⟨true,3,17⟩
    | .RD => ⟨false,1,5⟩
  | k+1 => (carry v k).next

/-- Arbitrary-length terminal separator, with a counted exact recursive carry. -/
theorem carry_right_exit (v : Variant) (k : Nat) :
    RightExit v B (xs k ++ [true]) (carry v k).cost
      (carry v k).state (true :: xs (carry v k).m) := by
  induction k with
  | zero =>
    intro R
    cases v <;> rfl
  | succ k ih =>
    cases hc : carry v k with
    | mk a m n =>
      rw [hc] at ih
      cases a with
      | false =>
        change RightExit v B (xs k ++ [true]) n B (true :: xs m) at ih
        have h := exit_B_xB_alt v ih
        rw [carry, hc]
        exact h
      | true =>
        change RightExit v B (xs k ++ [true]) n A (true :: xs m) at ih
        have h := exit_B_xA v ih
        rw [carry, hc]
        exact h

#print axioms LinearCode.right_exit
#print axioms LinearCode.c_right_exit
#print axioms carry_right_exit
end BB6.Agent43.PairedGapSweep
