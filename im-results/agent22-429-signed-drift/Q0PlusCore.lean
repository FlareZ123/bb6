import Q0FastBarrier

namespace BB429Q0Macro.RankBarrier
open BB429Q0Macro
set_option maxHeartbeats 8000000

/-- Retain only the oldest digit of the final row, which is precisely the
    delayed input needed for the first step beyond a two-row strip. -/
def rememberHead (head : Option Digit) (d : Digit) : Option Digit :=
  head.or (some d)

def nextPossible (a Q f : Nat) (head : Option Digit) : Bool :=
  match head with
  | none => false
  | some r => digits.any fun d => carryNum a Q f r d % 16 == 0

def stripPlus (a b e0 q1 e1 : Nat) : Nat → Nat → Nat → Nat → Nat → List Digit → Option Digit → Bool
  | 0,q,e,Q,f,pre,head => (q==q1) && (e==e1) && decide (cone a b e0 pre.reverse) && nextPossible a Q f head
  | n+1,q,e,Q,f,pre,head =>
    if q+3*(n+1)≤q1 ∧ q1≤q+6*(n+1) then
      digits.any fun d => digits.any fun r =>
        if carryNum a q e r d % 16=0 then
          digits.any fun z =>
            if carryNum a Q f d z % 16=0 then
              stripPlus a b e0 q1 e1 n (q+cost d) (carryY a q e r d)
                (Q+cost z) (carryY a Q f d z) (r::pre) (rememberHead head z)
            else false
        else false
    else false

theorem stripPlus_complete {a b e0 q1 e1 q e Q f Qf ff : Nat}
    {w v z : List Digit} (h : Carry a w v q e q1 e1)
    (h2 : Carry a v z Q f Qf ff) (he : 3*e≤q+a)
    (pre : List Digit) (hc : cone a b e0 (pre.reverse++w))
    (head : Option Digit)
    (hn : nextPossible a Qf ff (head.or z.head?)=true) :
    stripPlus a b e0 q1 e1 w.length q e Q f pre head=true := by
  induction h generalizing Q f Qf ff z pre head with
  | nil q e =>
    cases h2
    simpa [stripPlus] using And.intro (show cone a b e0 pre.reverse by simpa using hc) (by simpa using hn : nextPossible a Q f head=true)
  | @cons r d w v q e Q1 F1 hd ht ih =>
    cases h2 with
    | @cons _ t _ _ _ _ _ _ hdz htail =>
      have hb := carry_bounds (Carry.cons r d hd ht) he
      have hv : w.length=v.length := by
        exact (carry_bounds ht (carry_step_bound a q e r d he hd)).1
      have hbound : q+3*(w.length+1)≤Q1 ∧ Q1≤q+6*(w.length+1) := by
        simp only [List.length_cons] at hb
        omega
      simp only [List.length_cons,stripPlus,ite_eq_left hbound]
      apply List.any_eq_true.mpr
      refine ⟨d,mem_digits d,?_⟩
      apply List.any_eq_true.mpr
      refine ⟨r,mem_digits r,?_⟩
      rw [ite_eq_left hd]
      apply List.any_eq_true.mpr
      refine ⟨t,mem_digits t,?_⟩
      rw [ite_eq_left hdz]
      apply ih htail (carry_step_bound a q e r d he hd) (r::pre)
      · simpa [List.reverse_cons,List.append_assoc] using hc
      · cases head <;> simp [rememberHead] at * <;> assumption

def hasCrossPlus (a b k : Nat) : Bool :=
  (List.range ((a+b)/3+1)).any fun e0 =>
    (rowLayers a k [(b,e0)]).any fun s =>
      stripPlus a b e0 s.1 s.2 k b e0 s.1 s.2 [] none

theorem hasCrossPlus_of_carry {a b k e q f Q F : Nat}
    {w v z : List Digit} (hw : w.length=k) (he : 3*e≤a+b)
    (hc : cone a b e w) (h : Carry a w v b e q f)
    (h2 : Carry a v z q f Q F) (hn : nextPossible a Q F z.head?=true) :
    hasCrossPlus a b k=true := by
  unfold hasCrossPlus
  apply List.any_eq_true.mpr
  refine ⟨e,List.mem_range.mpr (by omega),?_⟩
  apply List.any_eq_true.mpr
  refine ⟨(q,f),?_,?_⟩
  · simpa [hw] using rowLayers_complete h [(b,e)] (by simp)
  · simpa [hw] using stripPlus_complete h h2 (by omega) [] (by simpa using hc) none (by simpa using hn)

#print axioms stripPlus_complete
#print axioms hasCrossPlus_of_carry
end BB429Q0Macro.RankBarrier
