import H215Root282Post
namespace H215
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] run

/-- An exact-clock version of the zero-separator return for the
    unary residue-one, odd-defect branch. -/
theorem double_zero_one_odd_exact
    (k q b v d e s a r : Nat)
    (hk : 2≤k+b) (hd : k+b=2*d)
    (he : d+4=3*e+s) (hs : s≤2)
    (hz : e+d+(v+q+2)+2=c0Eat s+2*a+r) :
    run (10+(6*k+9)*q + ((6*(k+b)+9)*v+2*(k+b)+5+(10*(k+b-2)+147)) +
      (d*(6*d+21)+16+9*e+c0Cost s+14*a))
      (doubleSection k (3*q) b (3*v+1) 0 0) =
    some (A0 (pre [true,true] (P (c0Base s+3*a) (c0Tail s)))
      (cons true (Z r blank))) := by
  have hL : Ones (3*v+1) blank=J v (cons true blank) := by
    rw [j_ones]
    exact (rep_add [true] (3*v) 1 blank).symm
  have h₁ := terminal_drain_uniform k q 0 (by omega)
    (P b (Ones (3*v+1) blank))
  rw [Padd,j_ones,hL] at h₁
  have h₁' : run (10+(6*k+9)*q) (doubleSection k (3*q) b (3*v+1) 0 0) =
    some (B1 (P (k+b) (J v (cons true blank))) (cons false (Z (q+1) blank))) := by
    unfold doubleSection
    rw [show terminalTail 0=blank by rfl,hL]
    simpa only [show terminalEntryCost 0=10 by rfl,Nat.mul_zero,Nat.add_zero,rep] using h₁
  have h₂ := terminal_one_scan (k+b) v 0 q (by omega)
  simp only [Nat.add_zero] at h₂
  rw [show k+b+1=2*d+1 by omega] at h₂
  have h₃ := odd_unary_tail_exit d (v+q+2) 2 e s a r hs (by omega) hz
  exact chain (chain h₁' h₂) h₃

theorem root282_exact_return :
    run 269466530982213 (doubleSection 873120 402975 9671438 4835716 0 0) =
      some (terminalSection 13163907 0 0 2) := by
  exact double_zero_one_odd_exact 873120 134325 9671438 1611905
    5272279 1757427 2 4387969 0 (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem root282_to_exact
    (h : run 130177570855276769999 (A0 blank blank)=some (Compressed.sem Compressed.root282Cfg)) :
    run 130177840321807752212 (A0 blank blank)=some (terminalSection 13163907 0 0 2) := by
  rw [Compressed.root282_sem] at h
  exact chain h root282_exact_return

#print axioms double_zero_one_odd_exact
#print axioms root282_exact_return
#print axioms root282_to_exact
end H215
