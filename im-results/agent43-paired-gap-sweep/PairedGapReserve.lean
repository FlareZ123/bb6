import PairedGapDrift
set_option autoImplicit false
namespace BB6.Agent43.PairedGapSweep
open Q

inductive WrapToken where
  | alt | cross
deriving Repr, DecidableEq

def WrapToken.left : WrapToken → List Bool
  | .alt => x
  | .cross => j

def WrapToken.right : WrapToken → List Bool
  | .alt => x
  | .cross => jCont

/-- Tokens are listed from the inner continuation outward, so each new
    token is prepended to the input word. -/
def wrapWord (W : List Bool) : List WrapToken → List Bool
  | [] => W
  | t::ts => wrapWord (t.left ++ W) ts

structure GapCarry where
  isA : Bool
  first : Nat
  middle : List Nat
  tail : Nat
deriving Repr

def GapCarry.state (r : GapCarry) : Q := if r.isA then A else B
def GapCarry.word (r : GapCarry) : List Bool := gapWord r.first r.middle r.tail
def GapCarry.good (r : GapCarry) : Prop := r.isA = true → 2 ≤ r.first

def WrapToken.need (t : WrapToken) (isA : Bool) : Nat :=
  match t with
  | .alt => if isA then 0 else 2
  | .cross => 2

def WrapToken.nextState (t : WrapToken) (isA : Bool) : Bool :=
  match t with
  | .alt => !isA
  | .cross => isA

def reserve (isA : Bool) : List WrapToken → Nat
  | [] => 0
  | t::ts => t.need isA + reserve (t.nextState isA) ts

def GapCarry.next (r : GapCarry) (t : WrapToken) : GapCarry :=
  match t, r.isA with
  | .alt, true => ⟨false,r.first+1,r.middle,r.tail⟩
  | .alt, false => ⟨true,r.first+5,r.middle,r.tail-2⟩
  | .cross, true => ⟨true,6,(r.first-2)::r.middle,r.tail-2⟩
  | .cross, false => ⟨false,0,(r.first+4)::r.middle,r.tail-2⟩

def GapCarry.finish (r : GapCarry) : List WrapToken → GapCarry
  | [] => r
  | t::ts => (r.next t).finish ts

theorem next_state (r : GapCarry) (t : WrapToken) :
    (r.next t).isA = t.nextState r.isA := by
  rcases r with ⟨b,a,gs,k⟩
  cases b <;> cases t <;> rfl

theorem next_tail (r : GapCarry) (t : WrapToken) :
    (r.next t).tail = r.tail - t.need r.isA := by
  rcases r with ⟨b,a,gs,k⟩
  cases b <;> cases t <;> simp [GapCarry.next, WrapToken.need]

theorem next_good (r : GapCarry) (t : WrapToken) :
    (r.next t).good := by
  rcases r with ⟨b,a,gs,k⟩
  cases b <;> cases t <;> simp [GapCarry.next, GapCarry.good]

theorem next_scan (v : Variant) (r : GapCarry) (t : WrapToken)
    (hg : r.good) (hk : t.need r.isA ≤ r.tail) :
    Scan v r.state r.word t.right (r.next t).state (r.next t).word := by
  rcases r with ⟨b,a,gs,k⟩
  cases b with
  | false =>
    cases t with
    | alt =>
      have h := gap_X_B v a gs (k-2)
      have e : k-2+2=k := by
        change 2 ≤ k at hk
        omega
      rw [e] at h
      exact h
    | cross =>
      have h := gap_J_B v a gs (k-2)
      have e : k-2+2=k := by
        change 2 ≤ k at hk
        omega
      rw [e] at h
      exact h
  | true =>
    cases t with
    | alt => exact gap_X_A v a gs k
    | cross =>
      have ha : 2 ≤ a := hg rfl
      have h := gap_J_A v (a-2) gs (k-2)
      have e : k-2+2=k := by
        change 2 ≤ k at hk
        omega
      rw [show a-2+2=a by omega, e] at h
      exact h

theorem wrap_one (v : Variant) (r : GapCarry) (t : WrapToken)
    (W : List Bool) (n : Nat)
    (h : RightExit v B W n r.state r.word)
    (hg : r.good) (hk : t.need r.isA ≤ r.tail) :
    ∃ m, RightExit v B (t.left ++ W) m (r.next t).state (r.next t).word := by
  have hs := next_scan v r t hg hk
  cases t with
  | alt => exact scan_wrapX v h hs
  | cross => exact scan_wrapJ v h hs

/-- No limit on the number of crossing tokens or on the tape length.
    The sole restriction is the exact reserve needed before the terminal
    run becomes short. -/
theorem reserve_right_exit (v : Variant) (ts : List WrapToken) (r : GapCarry)
    (W : List Bool) (n : Nat)
    (h : RightExit v B W n r.state r.word)
    (hg : r.good) (hk : reserve r.isA ts ≤ r.tail) :
    ∃ m, RightExit v B (wrapWord W ts) m (r.finish ts).state (r.finish ts).word := by
  induction ts generalizing W n r with
  | nil => exact ⟨n,h⟩
  | cons t ts ih =>
    have hneed : t.need r.isA ≤ r.tail := by
      simp only [reserve] at hk
      omega
    obtain ⟨m,hm⟩ := wrap_one v r t W n h hg hneed
    have hr : reserve (r.next t).isA ts ≤ (r.next t).tail := by
      rw [next_state, next_tail]
      simp only [reserve] at hk
      omega
    exact ih (r.next t) (t.left ++ W) m hm (next_good r t) hr

def initialGap (c : Carry) : GapCarry :=
  if c.isA then ⟨true,6,[],c.m-2⟩ else ⟨false,0,[],c.m+4⟩

/-- The first crossing above the terminal carry, with no bound on
    its inner alternating run. -/
theorem initialGap_right_exit (v : Variant) (b : Nat)
    (hb : (carry v b).isA = true → 2 ≤ (carry v b).m) :
    ∃ n, RightExit v B (j ++ (xs b ++ [true])) n
      (initialGap (carry v b)).state (initialGap (carry v b)).word := by
  have h := carry_right_exit v b
  cases hc : carry v b with
  | mk isA m cost =>
    rw [hc] at h hb
    cases isA with
    | false =>
      obtain ⟨n,hn⟩ := scan_wrapJ v h (scan_J_alt_B v m)
      exact ⟨n,hn⟩
    | true =>
      have hm : 2 ≤ m := hb rfl
      have hs := scan_J_alt_A_long v (m-2)
      rw [show m-2+2=m by omega] at hs
      obtain ⟨n,hn⟩ := scan_wrapJ v h hs
      exact ⟨n,hn⟩

/-- Complete counted exit for all terminal codes with a sufficiently
    long final run, even with arbitrarily many separators above it. -/
theorem long_terminal_right_exit (v : Variant) (b : Nat) (ts : List WrapToken)
    (hb : (carry v b).isA = true → 2 ≤ (carry v b).m)
    (hr : reserve (initialGap (carry v b)).isA ts ≤ (initialGap (carry v b)).tail) :
    ∃ n, RightExit v B (wrapWord (j ++ (xs b ++ [true])) ts) n
      ((initialGap (carry v b)).finish ts).state
      ((initialGap (carry v b)).finish ts).word := by
  obtain ⟨n,hn⟩ := initialGap_right_exit v b hb
  have hg : (initialGap (carry v b)).good := by
    cases h : (carry v b).isA <;> simp [initialGap, h, GapCarry.good]
  exact reserve_right_exit v ts _ _ n hn hg hr

/-- Exact reserve never exceeds two cells of X-count per wrapper.
    The sharper state-dependent reserve above is the preferred test. -/
theorem reserve_le (isA : Bool) (ts : List WrapToken) :
    reserve isA ts ≤ 2 * ts.length := by
  induction ts generalizing isA with
  | nil => simp [reserve]
  | cons t ts ih =>
    have h := ih (t.nextState isA)
    have hneed : t.need isA ≤ 2 := by cases t <;> cases isA <;> decide
    simp only [reserve, List.length_cons]
    omega

#print axioms initialGap_right_exit
#print axioms reserve_right_exit
#print axioms long_terminal_right_exit
#print axioms reserve_le
end BB6.Agent43.PairedGapSweep
