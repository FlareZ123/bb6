import D0LongGrammar
namespace BB6.Agent14Holdout11

def eightBlock : Nat → Nat → Nat
  | 0,s => s
  | n+1,s => pre 8 (4*eightBlock n s)

def eightCarry : Nat → List LongCarryBlock
  | 0 => []
  | n+1 => .ordinary 1 :: eightCarry n

theorem eightCarryWord (n s : Nat) : longWord (eightCarry n) s = eightBlock n s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [eightCarry,longWord,eightBlock,ih]

theorem eightCarryCost (n : Nat) : longCost (eightCarry n)=106*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [eightCarry,longCost,ih]; omega

/-- The outward ordinary-frame outputs and final 7→5 sweep exactly
    preserve every leading block of eight ones and two zeros. -/
theorem eightCarryOut (n x : Nat) :
    pre 4 (longOut (eightCarry n) x)=eightBlock n (pre 4 x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eightCarry,longOut,eightBlock,←ih]
    simp only [push111100,pre]
    omega

/-- A complete normal 5→7→5 excursion can be transported across an
    arbitrarily long unchanged prefix of 8/00 blocks. Its exact extra
    primitive cost is linear in the number of skipped blocks. -/
theorem emptyLeftEightLift (n s c x : Nat)
    (hs : ∃ a,s=pre 1 a)
    (base : ∀ k l, nrun c (d0 (frame k l) (pre 3 s)) =
      some (d0 (push110 (2*k) l) (pre 7 (4*x)))) :
    nrun (106*n+c+70) (d0 0 (pre 5 (4*eightBlock n s))) =
      some (d0 0 (pre 5 (4*eightBlock n (pre 4 x)))) := by
  have h := emptyLeftLongLift (eightCarry n) s c x hs base
  rw [eightCarryWord,eightCarryCost] at h
  rw [show 106*n+c+70=(106*n+c+16)+54 by omega,nrun_add,h,Option.bind_some]
  have g := emptyLeftSeven 0 (longOut (eightCarry n) x)
  simp only [Nat.mul_zero,Nat.zero_add,push111100] at g
  rw [show 16*longOut (eightCarry n) x+15=pre 4 (longOut (eightCarry n) x) by simp [pre]; omega] at g
  -- The 4/00 from the 7→5 sweep precedes the accumulated output.
  have g' : nrun 54 (d0 0 (pre 7 (4*longOut (eightCarry n) x))) =
      some (d0 0 (pre 5 (4*pre 4 (longOut (eightCarry n) x)))) := g
  rw [g']
  rw [eightCarryOut]

#print axioms eightCarryOut
#print axioms emptyLeftEightLift
end BB6.Agent14Holdout11
