import ProtectedBlocks

namespace H023.Frontier

/-- An ordinary four-cell counter round, with arbitrary left and right
tails and a symbolic protected-depth certificate. -/
theorem safe_counter_round (p n : Nat) (l v : Stream) :
    SafePath (D (pair true false 2 l) false
      (pair true false p (cons true (cons true (cons true v))))) (n+4)
      (6*p+18)
      (D l false (pair true false (p+3) (cons true v))) n := by
  have h := safe_triple p (n+4) (pair true false 2 l) v
  have h' : SafePath (D (pair true false 2 l) true (pair true false (p+1) (cons true v))) (n+4) 12
      (D l false (pair true false (p+3) (cons true v))) n := by
    apply guardedRun_sound
    rfl
  simpa only [show 6*p+6+12=6*p+18 by omega] using SafePath.join h h'

/-- Arbitrarily many ordinary counter rounds in a single guarded block. -/
theorem safe_counter_block (h p n : Nat) (l v : Stream) :
    SafePath (D (pair true false (2*h) l) false
      (pair true false p (rep true (2*h+1) v))) (n+4*h)
      (9*h*h+(6*p+9)*h)
      (D l false (pair true false (p+3*h) (cons true v))) n := by
  induction h generalizing p with
  | zero => simp; exact .nil _ _
  | succ h ih =>
    have h1 := safe_counter_round p (n+4*h) (pair true false (2*h) l) (rep true (2*h) v)
    have h2 := ih (p+3)
    have he : 2*(h+1)+1 = 2*h+1+1+1 := by omega
    have hc : 9*(h+1)*(h+1)+(6*p+9)*(h+1) =
        6*p+18+(9*h*h+(6*(p+3)+9)*h) := by
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    have h3 := SafePath.join h1 h2
    simpa only [he,hc,pair_succ,pair_zero,rep_succ,
      show 2*(h+1)=2*h+1+1 by omega,
      show n+4*(h+1)=n+4*h+4 by omega,show p+3+3*h=p+3*(h+1) by omega] using h3

#print axioms safe_counter_block
end H023.Frontier
