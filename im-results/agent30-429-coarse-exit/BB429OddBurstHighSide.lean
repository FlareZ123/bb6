import BB429OddBurstPump

namespace BB429.OddBurstHighSide
open BB429.OddBurstPump LowBoundary

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem scale_ge (m : Nat) : 16*m≤16^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have h : 0<16^m := Nat.pow_pos (by decide)
    omega

/-- The high-side companion to the zero pump.  The one-F burst overshoots
    the zero reset, but the exact overrun path lands on section 11. -/
theorem zero_to_eleven_overrun_return (m d e : Nat)
    (hm : 1≤m) (hd : 6≤d) (hp : d%4=2)
    (hu : d+19≤24*16^m-3)
    (hover : 5*(24*16^m-3)+36≤9*d)
    (heq : 2*e+17*d=13*(24*16^m-3)+101)
    (heven : e%2=0) (hege : 4≤e)
    (hreset : 35*d<23*(24*16^m-3)+187) :
    run (4*m+9) (prepared m d) =
      some (11,72*16^m+d+32) := by
  let X := 16^m
  let u := 24*X-3
  have hX : 1≤X := Nat.pow_pos (by decide)
  have hpow : 2^(4*m+3)=8*X := by
    rw [Nat.pow_add,Nat.pow_mul]
    change X*8=8*X
    omega
  have hbur : u+3=3*2^(4*m+3) := by
    rw [hpow]
    dsimp [u]
    omega
  have hcoord : 2*u+(u+12+d)=(prepared m d).2+3*(4*m+3) := by
    dsimp [u,prepared]
    omega
  have hr : run (4*m+3) (prepared m d)=some (phase u d) := by
    apply zero_burst _ _ _ _ hbur
    rw [hcoord]
  have hphase : (u+1)%4=d%4 := by
    dsimp [u,X]
    omega
  have hret := odd_burst_overrun_return u d e hd (by omega)
    hphase hu hover heq heven hege hreset
  rw [show 4*m+9=(4*m+3)+6 by omega,run_add,hr]
  simp only [Option.bind_some]
  simpa [u,X] using hret

/-- A false-phase section-11 burst followed by the complementary two-step
    block reaches the true-phase one-burst band and returns to section 0. -/
theorem eleven_high_return (m δ : Nat)
    (hm : 1≤m) (hd : 6≤δ) (hδ4 : δ%4=0)
    (hu : δ+29≤28*16^m-3)
    (hguard : 15*δ+120≤84*16^m)
    (hlo : 84*16^m≤63*δ+252)
    (hhi : 123*δ+432≤420*16^m) :
    run (4*m+7) (11,84*16^m+δ-(12*m+22)) =
      some (0,84*16^m+δ+40) := by
  let X := 16^m
  let u := 28*X-3
  let W := 84*X+δ-(12*m+22)
  let u1 := u-δ-2
  let D := 4*δ+16
  have hscale : 16*m≤X := by
    dsimp [X]
    exact scale_ge m
  have hW : 12*m+22≤84*X+δ := by
    have h := Nat.mul_le_mul_left 84 hscale
    dsimp [X] at h
    omega
  have hpow : 2^(4*m+1)=2*X := by
    rw [Nat.pow_add,Nat.pow_mul]
    change X*2=2*X
    omega
  have hu3 : u+3=14*2^(4*m+1) := by
    dsimp [u]
    rw [hpow]
    dsimp [X]
    omega
  have hcoord : 2*u+(u+12+δ)=2*11+W+3*(4*m+1) := by
    dsimp [u,W,X]
    omega
  have hburst : run (4*m+1) (11,W)=some (phase u δ) := by
    apply section_burst
    · rw [hu3,Nat.mul_comm]
      congr 1
      omega
    · rw [hcoord]
      simp [phase]
  have hfalse : (u+1)%4≠δ%4 := by
    dsimp [u,X]
    omega
  have hstep := two_step_false u δ hd (by omega) hfalse hu
  have hstep' : run 2 (phase u δ)=some (phase u1 D) := by
    simpa [phase,u1,D] using hstep
  have hphase : (u1+1)%4=D%4 := by
    dsimp [u1,D,u,X]
    omega
  have hD : 6≤D := by dsimp [D]; omega
  have hDeven : D%2=0 := by dsimp [D]; omega
  have hC : 3*u1+D=84*X+δ+1 := by
    dsimp [u1,D,u]
    omega
  have hguard' : 4*D+57≤3*u1+D := by
    rw [hC]
    dsimp [D]
    omega
  have hlo' : 3*u1+D+3≤16*D := by
    rw [hC]
    dsimp [D]
    omega
  have hhi' : 32*D≤5*(3*u1+D)+75 := by
    rw [hC]
    dsimp [D]
    omega
  have hret0 := cycle_one_test 0 u1 D hD hDeven hphase hguard' hlo' hhi'
  have hret : run 4 (phase u1 D)=some (0,84*X+δ+40) := by
    simpa [u1,D,u,X] using hret0
  rw [show 4*m+7=(4*m+1)+6 by omega,run_add,hburst]
  simp only [Option.bind_some]
  rw [show 6=2+4 by omega,run_add,hstep']
  simp only [Option.bind_some]
  exact hret

/-- On the adjacent high side, the same false-phase block enters the
    overrun-return corridor and lands back on section 11. -/
theorem eleven_high_overrun_return (m δ e : Nat)
    (hm : 1≤m) (hd : 6≤δ) (hδ4 : δ%4=0)
    (hu : δ+29≤28*16^m-3)
    (hu2 : 4*δ+35≤28*16^m-δ-5)
    (hover : 5*(28*16^m-δ-5)+36≤9*(4*δ+16))
    (heq : 2*e+17*(4*δ+16)=13*(28*16^m-δ-5)+101)
    (heven : e%2=0) (hege : 4≤e)
    (hreset : 35*(4*δ+16)<23*(28*16^m-δ-5)+187) :
    run (4*m+9) (11,84*16^m+δ-(12*m+22)) =
      some (11,84*16^m+δ+42) := by
  let X := 16^m
  let u := 28*X-3
  let W := 84*X+δ-(12*m+22)
  let u1 := u-δ-2
  let D := 4*δ+16
  have hscale : 16*m≤X := by
    dsimp [X]
    exact scale_ge m
  have hW : 12*m+22≤84*X+δ := by
    have h := Nat.mul_le_mul_left 84 hscale
    dsimp [X] at h
    omega
  have hpow : 2^(4*m+1)=2*X := by
    rw [Nat.pow_add,Nat.pow_mul]
    change X*2=2*X
    omega
  have hu3 : u+3=14*2^(4*m+1) := by
    dsimp [u]
    rw [hpow]
    dsimp [X]
    omega
  have hcoord : 2*u+(u+12+δ)=2*11+W+3*(4*m+1) := by
    dsimp [u,W,X]
    omega
  have hburst : run (4*m+1) (11,W)=some (phase u δ) := by
    apply section_burst
    · rw [hu3,Nat.mul_comm]
      congr 1
      omega
    · rw [hcoord]
      simp [phase]
  have hfalse : (u+1)%4≠δ%4 := by
    dsimp [u,X]
    omega
  have hstep := two_step_false u δ hd (by omega) hfalse hu
  have hstep' : run 2 (phase u δ)=some (phase u1 D) := by
    simpa [phase,u1,D] using hstep
  have hphase : (u1+1)%4=D%4 := by
    dsimp [u1,D,u,X]
    omega
  have hD : 6≤D := by dsimp [D]; omega
  have hDeven : D%2=0 := by dsimp [D]; omega
  have hret0 := odd_burst_overrun_return u1 D e hD hDeven hphase hu2
    hover heq heven hege hreset
  have hret : run 6 (phase u1 D)=some (11,84*X+δ+42) := by
    simpa [u1,D,u,X] using hret0
  rw [show 4*m+9=(4*m+1)+8 by omega,run_add,hburst]
  simp only [Option.bind_some]
  rw [show 8=2+6 by omega,run_add,hstep']
  simp only [Option.bind_some]
  exact hret

#print axioms zero_to_eleven_overrun_return
#print axioms eleven_high_return
#print axioms eleven_high_overrun_return

end BB429.OddBurstHighSide
