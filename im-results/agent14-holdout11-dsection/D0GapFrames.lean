import D0LongGrammar
namespace BB6.Agent14Holdout11

/-- A four-zero gap after a 2 mod 3 run transfers nine ones to
    the untouched suffix, leaving an even/odd stack of triple frames. -/
theorem gapFourJump (p l t : Nat) :
    nrun (7*p+34) (d0 l (pre (3*(p+1)+2) (16*t))) =
      some (d0 (push110 p l) (pre 9 t)) := by
  rw [pre_add,show 7*p+34=7*(p+1)+(5+(8+14)) by omega,
    nrun_add,triplePump,Option.bind_some,nrun_add]
  have h : pre 2 (16*t)=32*(2*t)+3 := by simp [pre]; omega
  rw [h,d0Gap,Option.bind_some,nrun_add]
  have g := d0Odd 0 (2*push110 (p+1) l) t
  simp only [Nat.mul_zero,Nat.zero_add,Nat.pow_zero,Nat.one_mul] at g
  have hL : pre 3 (2*(2*push110 (p+1) l))=32*push110 (p+1) l+7 := by simp [pre]; omega
  rw [hL] at g
  rw [g,Option.bind_some,
    show 4*(2*push110 (p+1) l)+3=push110 (p+2) l by simp [push110]; omega,
    backTwo]
  rw [show 4*t+3=pre 2 t by simp [pre]; omega,←pre_add]

/-- Six zeros instead of four allow the complete zero-frame scan. -/
theorem gapScanAny (p l t : Nat) :
    nrun (7*p+91) (d0 l (pre (3*(p+1)+2) (64*t))) =
      some (d0 (zeroFrame (p+3) l) t) := by
  rw [show 64*t=16*(4*t) by omega,show 7*p+91=(7*p+34)+57 by omega,
    nrun_add,gapFourJump,Option.bind_some]
  have q := zeroScanAny 1 (push110 p l) t
  simp only [Nat.reduceAdd,Nat.reduceMul] at q
  rw [q,zeroFrame,←push110_add,show 3+p=p+3 by omega]
  rfl

/-- A one-zero gap after a 1 mod 3 run is an immediate zero-frame scan. -/
theorem oneGapScan (p l t : Nat) :
    nrun (7*p+8) (d0 l (pre (3*p+1) (2*t))) =
      some (d0 (zeroFrame p l) t) := by
  rw [pre_add,show 7*p+8=7*p+8 by omega,nrun_add,triplePump,Option.bind_some]
  have h : pre 1 (2*t)=4*t+1 := by simp [pre]; omega
  rw [h,d0Single,zeroFrame]

#print axioms gapFourJump
#print axioms gapScanAny
#print axioms oneGapScan
end BB6.Agent14Holdout11
