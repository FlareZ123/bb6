import ProtectedCounter

namespace H023.Frontier

theorem safe_d00 (l r : Stream) (n : Nat) :
    SafePath (D l false (cons false r)) (n+1) 3
      (E l (cons true (cons true r))) n := by
  apply guardedRun_sound
  rfl

theorem safe_e01 (l r : Stream) (n : Nat) :
    SafePath (E (cons false (cons true l)) r) (n+2) 2
      (E l (cons true (cons true r))) n := by
  apply guardedRun_sound
  rfl

theorem safe_sweepE (k n : Nat) (l r : Stream) :
    SafePath (E (pair false true k l) r) (n+2*k) (2*k)
      (E l (pair true true k r)) n := by
  induction k generalizing r with
  | zero => simp; exact .nil _ _
  | succ k ih =>
    have h := SafePath.join
      (safe_e01 (pair false true k l) r (n+2*k))
      (ih (cons true (cons true r)))
    have he : pair true true k (cons true (cons true r)) = pair true true (k+1) r :=
      pair_append true true k 1 r
    rw [he,show n+2*k+2=n+2*(k+1) by omega,show 2+2*k=2*(k+1) by omega] at h
    exact h

theorem safe_single_tail (p n : Nat) (l : Stream) :
    SafePath (D l false (unary p 1)) (n+1) (4*p+7)
      (E l (rep true (2*p+4) zero)) n := by
  have h1 := safe_sweepRight p (n+1) l (cons true zero)
  have h2 := safe_d01 (pair false true p l) zero false (n+1+2*p)
  have h2' : SafePath (D (pair false true p l) false (cons true zero)) (n+1+2*p) 2
      (D (pair false true (p+1) l) false zero) (n+1+2*p+2) := by
    simpa only [pair_succ,zero_cons] using h2
  have h3 := safe_d00 (pair false true (p+1) l) zero (n+2*(p+1))
  rw [show n+2*(p+1)+1=n+1+2*p+2 by omega] at h3
  have h4 := safe_sweepE (p+1) n l (cons true (cons true zero))
  have h3' : SafePath (D (pair false true (p+1) l) false zero) (n+1+2*p+2) 3
      (E (pair false true (p+1) l) (cons true (cons true zero))) (n+2*(p+1)) := by
    simpa only [zero_cons] using h3
  have h := SafePath.join h1 (SafePath.join h2' (SafePath.join h3' h4))
  rw [show 2*p+(2+(3+2*(p+1)))=4*p+7 by omega,pair_ones] at h
  have he : rep true (2*(p+1)) (cons true (cons true zero)) = rep true (2*p+4) zero := by
    simpa only [rep_succ,rep_zero,show 2*(p+1)+2=2*p+4 by omega] using rep_append true (2*(p+1)) 2 zero
  rw [he] at h
  exact h

theorem safe_reset (p n : Nat) (l : Stream) :
    SafePath (D (cons true (cons false l)) false (unary p 1)) (n+2) (4*p+12)
      (D l false (unary 1 (2*p+3))) n := by
  have h1 := safe_single_tail p (n+1) (cons true (cons false l))
  have h2 : SafePath (E (cons true (cons false l)) (rep true (2*p+4) zero)) (n+1) 5
      (D l false (unary 1 (2*p+3))) n := by
    apply guardedRun_sound
    rw [show 2*p+4=2*p+3+1 by omega,show 2*p+3=2*p+2+1 by omega]
    rfl
  simpa only [show n+1+1=n+2 by omega,show 4*p+7+5=4*p+12 by omega] using SafePath.join h1 h2

#print axioms safe_reset
end H023.Frontier
