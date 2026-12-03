import G16MassHeadEval
import G16RopeKernel
namespace G16HeadKernel
open G16MassRope G16MassWords G16MassHeadEval G16RopeKernel
inductive HeadChecked (t : Tail) (s y b : Nat) (o : Word) : Prop
  | intro (h : HeadEval t s y b o) : HeadChecked t s y b o
theorem HeadChecked.sound {t : Tail} {s y b : Nat} {o : Word}
    (h : HeadChecked t s y b o) : HeadEval t s y b o := by
  cases h with | intro h => exact h
theorem head_checked_root {t : Tail} {s y b : Nat} {o : Word}
    (h : HeadChecked t s y b o) : Checked (some (s,t)) 0 y b o :=
  .intro h.sound
theorem head_checked_join {lt rt t : Tail} {s v y z a b sr c : Nat}
    {l r o : Word}
    (hl : HeadChecked lt s y a l) (hr : HeadChecked rt sr z b r)
    (hs : y+v=sr) (ht : joinTail lt v rt=t)
    (ho : cat l (bump a r)=o) (hc : (if r.isNone then a+b else b)=c) :
    HeadChecked t s z c o := by
  subst sr
  subst t
  subst o
  subst c
  exact .intro (headEval_join hl.sound hr.sound)
#print axioms head_checked_root
#print axioms head_checked_join
end G16HeadKernel
