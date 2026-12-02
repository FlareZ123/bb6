import ArbitraryTail
namespace H023

/-- Finite alternating prefixes can be evaluated without inspecting the suffix. -/
theorem counterTail_reset (n p : Nat) (v : Stream) :
    run (4*p+12) (D (pair true false (n+1) v) false (unary p 1)) =
      some (D (pair true false n v) false (unary 1 (2*p+3))) := by
  have h1 := single_tail p (pair true false (n+1) v)
  have h2 := e1 (cons false (pair true false n v)) (rep true (2*p+3) zero) true
  have h3 := d11 (pair true false n v) (rep true (2*p+2) zero) false false
  have h1' : run (4*p+7) (D (pair true false (n+1) v) false (unary p 1)) =
      some (E (cons true (cons false (pair true false n v)))
        (cons true (rep true (2*p+3) zero))) := by
    simpa only [pair_succ, show 2*p+4=2*p+3+1 by omega, rep_succ] using h1
  have h := join h1' (join h2 h3)
  simpa only [unary,pair_succ,pair_zero,Bool.not_false,
    show 2*p+3=2*p+2+1 by omega,rep_succ,show 4*p+7+(1+4)=4*p+12 by omega] using h

theorem counterTail_last (p m : Nat) (v : Stream) :
    run (6*p+10) (D (pair true false 1 v) false (unary p (m+3))) =
      some (D v false (cons false (cons false (unary (p+1) (m+1))))) := by
  let x := unary (p+1) (m+1)
  have h1 : run (6*p+6) (D (pair true false 1 v) false (unary p (m+3))) =
      some (D (pair true false 1 v) true x) := by
    simpa only [unary,x,show m+3=m+1+1+1 by omega,rep_succ] using
      triple p (pair true false 1 v) (rep true m zero)
  have hx : x = cons true (tl x) := by simp [x,unary,pair_succ]
  have h2 := d11 v (tl x) true false
  rw [←hx] at h2
  have h2' : run 4 (D (pair true false 1 v) true x) =
      some (D v false (cons false (cons false x))) := by
    simpa only [pair_succ,pair_zero,Bool.not_true] using h2
  have h := join h1 h2'
  simpa only [x,show 6*p+6+4=6*p+10 by omega] using h

theorem counterTail_two (n p m : Nat) (v : Stream) :
    run (6*p+18) (D (pair true false (n+2) v) false (unary p (m+3))) =
      some (D (pair true false n v) false (unary (p+3) (m+1))) := by
  simpa only [unary,pair_append,show 2+n=n+2 by omega,
    show m+3=m+1+1+1 by omega,rep_succ] using
    altTriple p (pair true false n v) (rep true m zero)

structure CounterOut where
  cost : Nat
  extra : Bool
  p : Nat
  m : Nat
  deriving Repr, DecidableEq

def CounterOut.word (o : CounterOut) : Stream :=
  if o.extra then cons false (cons false (unary o.p o.m)) else unary o.p o.m

def CounterOut.addCost (c : Nat) (o : CounterOut) : CounterOut :=
  {o with cost := c+o.cost}

@[simp] theorem CounterOut.addCost_cost (c : Nat) (o : CounterOut) :
  (o.addCost c).cost = c+o.cost := rfl
@[simp] theorem CounterOut.addCost_word (c : Nat) (o : CounterOut) :
  (o.addCost c).word = o.word := rfl

/-- The arithmetic recurrence is total and structurally recursive on pair count.
    The input right tail has odd positive length. -/
def evalCounter : Nat → Nat → Nat → CounterOut
  | 0,p,m => ⟨0,false,p,m⟩
  | 1,p,m => if m=1 then ⟨4*p+12,false,1,2*p+3⟩
             else ⟨6*p+10,true,p+1,m-2⟩
  | n+2,p,m =>
    if m=1 then (evalCounter (n+1) 1 (2*p+3)).addCost (4*p+12)
    else (evalCounter n (p+3) (m-2)).addCost (6*p+18)

theorem evalCounter_sound (n p m : Nat) (hm : m%2=1) (v : Stream) :
    run (evalCounter n p m).cost (D (pair true false n v) false (unary p m)) =
      some (D v false (evalCounter n p m).word) := by
  induction n using Nat.strongRecOn generalizing p m with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero =>
        by_cases h : m=1
        · subst m
          simpa [evalCounter,CounterOut.word] using counterTail_reset 0 p v
        · let a := m-3
          have ha : m=a+3 := by omega
          have hb : m-2=a+1 := by omega
          simpa only [evalCounter,if_neg h,CounterOut.word,if_true,hb,ha] using
            counterTail_last p a v
      | succ n =>
        by_cases h : m=1
        · subst m
          have hr := counterTail_reset (n+1) p v
          have hs := ih (n+1) (by omega) 1 (2*p+3) (by omega)
          have hh := join hr hs
          simpa only [evalCounter,if_true,CounterOut.addCost_cost,CounterOut.addCost_word] using hh
        · let a := m-3
          have ha : m=a+3 := by omega
          have hb : m-2=a+1 := by omega
          have hr := counterTail_two n p a v
          have hs := ih n (by omega) (p+3) (a+1) (by omega)
          have hh := join hr hs
          simpa only [evalCounter,if_neg h,CounterOut.addCost_cost,CounterOut.addCost_word,ha,hb] using hh

#print axioms evalCounter_sound
end H023
