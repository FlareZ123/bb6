import Double
namespace H023

/-- 101 followed by two 10-pairs transfers them onto the left, independently of both tails. -/
theorem markedTransfer_one (l v : Stream) :
    run 14 (D l false (cons true (cons false (cons true (pair true false 2 v))))) =
      some (D (pair false true 2 l) false (cons true (cons false (cons true v)))) := rfl

theorem markedTransfer_many (n : Nat) (l v : Stream) :
    run (14*n) (D l false (cons true (cons false (cons true (pair true false (2*n) v))))) =
      some (D (pair false true (2*n) l) false (cons true (cons false (cons true v)))) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have h := join (markedTransfer_one l (pair true false (2*n) v)) (ih (pair false true 2 l))
    simpa only [pair_append, show 14+14*n=14*(n+1) by omega,
      show 2+2*n=2*(n+1) by omega, show 2*n+2=2*(n+1) by omega] using h

/-- A triple consumes two zeros on the left even when the remaining tapes are arbitrary. -/
theorem zeroTriple (p : Nat) (l v : Stream) :
    run (6*p+10) (D (cons false (cons false l)) false
      (pair true false p (cons true (cons true (cons true v))))) =
      some (D l false (pair true false (p+2) (cons true v))) := by
  have h1 := triple p (cons false (cons false l)) v
  have h2 : run 4 (D (cons false (cons false l)) true
      (pair true false (p+1) (cons true v))) =
      some (D l false (pair true false (p+2) (cons true v))) := by
    simpa only [pair_succ, Bool.not_false] using
      d11 l (cons false (pair true false p (cons true v))) false false
  have h := join h1 h2
  simpa only [show 6*p+6+4=6*p+10 by omega] using h

/-- The alternating counter round with an arbitrary left tail and an arbitrary right tail. -/
theorem altTriple (p : Nat) (l v : Stream) :
    run (6*p+18) (D (pair true false 2 l) false
      (pair true false p (cons true (cons true (cons true v))))) =
      some (D l false (pair true false (p+3) (cons true v))) := by
  let x := pair true false (p+1) (cons true v)
  have h1 : run (6*p+6) (D (pair true false 2 l) false
      (pair true false p (cons true (cons true (cons true v))))) =
      some (D (pair true false 2 l) true x) := triple p _ v
  have hx : x = cons true (tl x) := by simp [x,pair_succ]
  have h2 := d11 (cons true (cons false l)) (tl x) true false
  rw [←hx] at h2
  have h2' : run 4 (D (pair true false 2 l) true x) =
      some (D (cons true (cons false l)) false (cons false (cons false x))) := by
    simpa only [pair_succ,pair_zero,Bool.not_true] using h2
  have h3 := d00 (cons true (cons false l)) (cons false x)
  have h4 := e1 (cons false l) (cons true (cons false x)) true
  have h5 := d11 l (cons false x) false false
  have h := join h1 (join h2' (join h3 (join h4 h5)))
  simpa only [x,pair_succ,Bool.not_false,show 6*p+6+(4+(3+(1+4)))=6*p+18 by omega] using h

#print axioms markedTransfer_many
#print axioms zeroTriple
#print axioms altTriple
end H023
