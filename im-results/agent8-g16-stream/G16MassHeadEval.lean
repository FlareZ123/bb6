import G16MassAdjacentSingle

namespace G16MassHeadEval
open G16MassRope G16MassWords

/-- At the first group the incoming state and the head enter only as
their sum. This holds for arbitrary tail and pending mass, not just
a particular root or a zero-pending transfer. -/
theorem step_head_sum (x u : Nat) : step x u = step 0 (x+u) := by
  simp [step]

theorem run_head_sum (x a u : Nat) (us : List Nat) :
    run x a (u::us)=run 0 a ((x+u)::us) := by
  simp only [run,step_head_sum x u]

/-- Normalize transfer keys by the syntactic tail and total first sum,
rather than the head and incoming state separately. -/
def HeadEval (t : Tail) (s y b : Nat) (o : Word) : Prop :=
  Eval (some (s,t)) 0 y b o

theorem headEval_to_eval {t : Tail} {u x y b : Nat} {o : Word}
    (h : HeadEval t (x+u) y b o) : Eval (some (u,t)) x y b o := by
  change run 0 0 ((x+u)::t.denote)=(y,b,list o) at h
  change run x 0 (u::t.denote)=(y,b,list o)
  rw [run_head_sum]
  exact h

theorem headEval_join {lt rt : Tail} {s v y z a b : Nat} {l r : Word}
    (hl : HeadEval lt s y a l) (hr : HeadEval rt (y+v) z b r) :
    HeadEval (joinTail lt v rt) s z (if r.isNone then a+b else b) (cat l (bump a r)) := by
  exact eval_cat hl (headEval_to_eval hr)

#print axioms run_head_sum
#print axioms headEval_to_eval
#print axioms headEval_join
end G16MassHeadEval
