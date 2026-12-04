import AdmissibleFrontier

namespace H023.Frontier
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The difficult-looking two-zero gate has a fixed 431-step
    arbitrary-tail prefix. It only requires the next cell to be zero. -/
theorem z2_prefix (l : Stream) :
    run 431 (E (rep false 2 (pair false true 8 (cons false l))) (rep true 6 zero)) =
      some (D (cons false l) true (unary 9 11)) := by
  rfl

theorem z2_large (n : Nat) :
    run (4*n+435)
      (E (rep false 2 (pair false true (8+n) zero)) (rep true 6 zero)) =
      some (root (unary (n+10) 11)) := by
  have h : run 431
      (E (rep false 2 (pair false true (8+n) zero)) (rep true 6 zero)) =
      some (D (pair false true n zero) true (unary 9 11)) := by
    rw [←pair_append]
    cases n with
    | zero => simpa only [pair_zero,zero_cons] using z2_prefix zero
    | succ n => simpa only [pair_succ] using z2_prefix (cons true (pair false true n zero))
  have h' := contact_D_transfer n (cons false (unary 8 11))
  have hh := join h h'
  simpa only [unary,←pair_succ,pair_append,show 431+(4*n+4)=4*n+435 by omega,
    show n+1+9=n+10 by omega] using hh

theorem z2_four :
    run 42 (E (rep false 2 (pair false true 4 zero)) (rep true 6 zero)) =
      some (root (unary 5 6)) := by
  simp [run,step,left,right,D,E,root,unary,pair_succ,rep_succ]

theorem z2_six :
    run 90 (E (rep false 2 (pair false true 6 zero)) (rep true 6 zero)) =
      some (root (unary 8 4)) := by
  simp [run,step,left,right,D,E,root,unary,pair_succ,rep_succ]

#print axioms z2_prefix
#print axioms z2_large
#print axioms z2_four
#print axioms z2_six
end H023.Frontier
