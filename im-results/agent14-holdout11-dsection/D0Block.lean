import D0Decision
namespace BB6.Agent14Holdout11

/-- Prefix n copies of nearest-first 110 onto a stack. -/
def push110 : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => 8*push110 n a+3

/-- Prefix n copies of nearest-first 111100 onto a stack. -/
def push111100 : Nat → Nat → Nat
  | 0,a => a
  | n+1,a => 64*push111100 n a+15

theorem push110_add (n m a : Nat) : push110 (n+m) a=push110 n (push110 m a) := by
  induction n with
  | zero => simp [push110]
  | succ n ih => rw [show n+1+m=(n+m)+1 by omega,push110,push110,ih]

theorem push111100_add (n m a : Nat) : push111100 (n+m) a=push111100 n (push111100 m a) := by
  induction n with
  | zero => simp [push111100]
  | succ n ih => rw [show n+1+m=(n+m)+1 by omega,push111100,push111100,ih]

/-- Exact triple pump with arbitrary left and right tails. -/
theorem triplePump (n l r : Nat) :
    nrun (7*n) (d0 l (pre (3*n) r)) = some (d0 (push110 n l) r) := by
  induction n generalizing l with
  | zero => simp [pre,push110,nrun]
  | succ n ih =>
    rw [show 7*(n+1)=7+7*n by omega,nrun_add,show 3*(n+1)=3*n+3 by omega,pre_three,
      d0Triple,Option.bind_some,ih,←show push110 1 l=8*l+3 by simp [push110]]
    rw [←push110_add]

/-- Two leftward returns consume two 110 frames. -/
theorem restorePair (l b : Nat) :
    nrun 20 (d0 (4*push110 2 l+3) (2*b)) =
      some (d0 (4*l+3) (8*(16*b+15))) := by
  rw [show (20:Nat)=10+10 by decide,nrun_add]
  have h := d0Even 0 (push110 1 l) b
  have hL : 4*push110 2 l+3=pre 4 (2*push110 1 l) := by simp [push110,pre]; omega
  rw [hL] at *
  simp only [Nat.pow_zero,Nat.one_mul] at h
  rw [h,Option.bind_some]
  have g := d0Odd 1 l (4*b+3)
  have hL' : 8*push110 1 l+7=pre 5 (2*l) := by simp [push110,pre]; omega
  rw [hL']
  simp only [Nat.pow_one] at g
  have hR : 2*(4*(4*(4*b+3)+3))=8*(16*b+15) := by omega
  rw [hR] at g
  exact g

/-- Restore any number of frame pairs after the first pair. -/
theorem restorePump (m l b : Nat) :
    nrun (20*m) (d0 (4*push110 (2*m) l+3) (8*b)) =
      some (d0 (4*l+3) (8*push111100 m b)) := by
  induction m generalizing b with
  | zero => simp [push110,push111100,nrun]
  | succ m ih =>
    rw [show 20*(m+1)=20+20*m by omega,nrun_add,
      show 2*(m+1)=2+2*m by omega,push110_add,
      show 8*b=2*(4*b) by omega,restorePair,Option.bind_some,
      show 8*(16*(4*b)+15)=8*push111100 1 b by simp [push111100]; omega,
      ih,←push111100_add]

/-- A whole right sweep and left restoration leaves the original left tail
    prefixed by 11. The remaining right stack is divisible by eight. -/
theorem sweepRestore (m l b : Nat) :
    nrun (34*m+42) (d0 l (pre (6*m+7) (4*b))) =
      some (d0 (4*l+3) (8*push111100 m (16*b+15))) := by
  have hc : 6*m+7=3*(2*m+2)+1 := by omega
  rw [hc,pre_add,show 34*m+42=7*(2*m+2)+(8+(20+20*m)) by omega,
    nrun_add,triplePump,Option.bind_some,nrun_add]
  have h := d0Single (push110 (2*m+2) l) (2*b)
  have hr : pre 1 (4*b)=4*(2*b)+1 := by simp [pre]; omega
  rw [hr,h,Option.bind_some,nrun_add,show 2*m+2=2+2*m by omega,push110_add,
    restorePair,Option.bind_some,restorePump]

/-- Exact empty-left return for every odd first run 7 mod 6, with any tail
    beyond the first two zeros. -/
theorem emptyLeftSeven (m b : Nat) :
    nrun (34*m+54) (d0 0 (pre (6*m+7) (4*b))) =
      some (d0 0 (pre 5 (4*push111100 m (16*b+15)))) := by
  rw [show 34*m+54=(34*m+42)+12 by omega,nrun_add,sweepRestore,Option.bind_some]
  have h := d0Back 0 0 (4*push111100 m (16*b+15))
  simpa [pre,← Nat.mul_assoc] using h

/-- Empty-left return after a first 5/00 block is merged into a run of
    length 4 mod 6; valid with any tail after the latter run's two zeros. -/
theorem emptyLeftFiveFour (m b : Nat) :
    nrun (34*m+72) (d0 0 (pre 5 (4*pre (6*m+4) (4*b)))) =
      some (d0 0 (pre 7 (4*push111100 m (16*b+15)))) := by
  have hR : pre 5 (4*pre (6*m+4) (4*b))=8*(4*pre (6*m+4) (4*b)*4+3)+7 := by
    simp [pre]; omega
  rw [hR,show 34*m+72=7+(9+((34*m+42)+14)) by omega,nrun_add,d0Triple,Option.bind_some,nrun_add]
  -- The next run is positive; expose its first one for the merge.
  have hP' : 4*pre (6*m+4) (4*b)*4+3=32*pre (6*m+3) (4*b)+19 := by
    rw [show 6*m+4=(6*m+3)+1 by omega,pre]
    omega
  rw [hP',d0Merge,Option.bind_some,nrun_add]
  have hM : 16*pre (6*m+3) (4*b)+15=pre (6*m+7) (4*b) := by
    rw [show 6*m+7=(6*m+3)+4 by omega]
    simp only [pre]; omega
  rw [hM,sweepRestore,Option.bind_some]
  have h := d0Back 2 0 (4*push111100 m (16*b+15))
  simpa [pre,← Nat.mul_assoc] using h

#print axioms emptyLeftSeven
#print axioms emptyLeftFiveFour
end BB6.Agent14Holdout11
