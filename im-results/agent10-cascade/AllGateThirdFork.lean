import RayDepthResidue
import ForcedThirdValuationSource

set_option maxHeartbeats 0

namespace CascadeAllGateThirdFork

open CascadeRayDepthResidue CascadeRayDepthHensel CascadeRayPeriod
open CascadeForcedThirdValuation CascadeResetInverse

/-- The canonical even ray of a surviving #746 fatal gate. -/
def rayState (n j : Nat) : Nat :=
  4*2^n+n-1-(2*n+3)*2^j

/-- The Hensel depth selector is always even: every new digit is
    multiplied by the even period 2*3^k. -/
private theorem depthResidue_even (n k : Nat) :
    depthResidue n k % 2 = 0 := by
  induction k with
  | zero =>
      simp [depthResidue]
  | succ k ih =>
      dsimp [depthResidue]
      rw [Nat.add_mod, ih]
      have hper : depthPeriod k % 2 = 0 := by
        simp [depthPeriod, Nat.mul_mod]
      rw [Nat.mul_mod]
      simp [hper]

/-- Elementary growth needed to place all 27 Hensel lifts well inside
    the physical high-output window, uniformly from n=257 onward. -/
private theorem c_small (n : Nat) (hn : 257≤n) :
    2*n+3 < 2^(n-61) := by
  have h : ∀ m : Nat, 2*(m+257)+3 < 2^(m+196) := by
    intro m
    induction m with
    | zero =>
        have hpow : 2^10 ≤ 2^196 :=
          Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by decide : 10≤196)
        have hlin : 2*257+3 < 2^10 := by decide
        omega
    | succ m ih =>
        have hlin :
            2*(m+1+257)+3 ≤ 2*(2*(m+257)+3) := by omega
        have hmul :
            2*(2*(m+257)+3) < 2*(2^(m+196)) :=
          Nat.mul_lt_mul_of_pos_left ih (by decide : 0<2)
        have hpow : 2^(m+1+196)=2*(2^(m+196)) := by
          calc
            2^(m+1+196) = 2^((m+196)+1) := by congr 1; omega
            _ = 2*2^(m+196) := by rw [Nat.pow_succ]
        calc
          2*(m+1+257)+3 ≤ 2*(2*(m+257)+3) := hlin
          _ < 2*(2^(m+196)) := hmul
          _ = 2^(m+1+196) := hpow.symm
  calc
    2*n+3 = 2*((n-257)+257)+3 := by omega
    _ < 2^((n-257)+196) := h (n-257)
    _ = 2^(n-61) := by congr 1; omega

private theorem c_mul_pow_bound52 (n j : Nat)
    (hn : 257≤n) (hj : j≤52) :
    (2*n+3)*2^j < 2^(n-9) := by
  have hc := c_small n hn
  have hpow : 2^j≤2^52 :=
    Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hj
  have h1 : (2*n+3)*2^j ≤ (2*n+3)*2^52 :=
    Nat.mul_le_mul_left _ hpow
  have h2 : (2*n+3)*2^52 < 2^(n-61)*2^52 :=
    Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide : 0<(2:Nat)))
  have h3 : 2^(n-61)*2^52=2^(n-9) := by
    calc
      _ = 2^((n-61)+52) := by rw [←Nat.pow_add]
      _ = 2^(n-9) := by congr 1; omega
  rw [h3] at h2
  omega

private theorem c_mul_pow_bound53 (n j : Nat)
    (hn : 257≤n) (hj : j≤53) :
    (2*n+3)*2^j < 2^(n-8) := by
  have hc := c_small n hn
  have hpow : 2^j≤2^53 :=
    Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hj
  have h1 : (2*n+3)*2^j ≤ (2*n+3)*2^53 :=
    Nat.mul_le_mul_left _ hpow
  have h2 : (2*n+3)*2^53 < 2^(n-61)*2^53 :=
    Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide : 0<(2:Nat)))
  have h3 : 2^(n-61)*2^53=2^(n-8) := by
    calc
      _ = 2^((n-61)+53) := by rw [←Nat.pow_add]
      _ = 2^(n-8) := by congr 1; omega
  rw [h3] at h2
  omega

private theorem pow_big (n : Nat) (hn : 257≤n) :
    16*n+256 < 2^n := by
  have hc := c_small n hn
  have hmul :
      2^61*(2*n+3) < 2^61*2^(n-61) :=
    Nat.mul_lt_mul_of_pos_left hc (Nat.pow_pos (by decide : 0<(2:Nat)))
  have hpow : 2^61*2^(n-61)=2^n := by
    calc
      _ = 2^(61+(n-61)) := by rw [←Nat.pow_add]
      _ = 2^n := by congr 1; omega
  have h64 : 64≤2^61 := by
    have hh := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by decide : 6≤61)
    simpa using hh
  have hlin : 16*n+256 < 64*(2*n+3) := by omega
  have hmul2 : 64*(2*n+3) ≤ 2^61*(2*n+3) :=
    Nat.mul_le_mul_right (2*n+3) h64
  calc
    16*n+256 < 64*(2*n+3) := hlin
    _ ≤ 2^61*(2*n+3) := hmul2
    _ < 2^61*2^(n-61) := hmul
    _ = 2^n := hpow

private theorem ray_sub_bound (n j : Nat)
    (hn : 257≤n) (hj : j≤53) :
    (2*n+3)*2^j ≤ 4*2^n+n-1 := by
  have hc := c_mul_pow_bound53 n j hn hj
  have hp : 2^(n-8)≤2^n :=
    Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega)
  omega

private theorem ray_sum (n j : Nat)
    (hn : 257≤n) (hj : j≤53) :
    2*rayState n j+5+2*((2*n+3)*2^j) = 8*2^n+2*n+3 := by
  have hb := ray_sub_bound n j hn hj
  calc
    2*rayState n j+5+2*((2*n+3)*2^j)
        = 2*(rayState n j+(2*n+3)*2^j)+5 := by omega
    _ = 2*(4*2^n+n-1)+5 := by
      change 2*((4*2^n+n-1-(2*n+3)*2^j)+(2*n+3)*2^j)+5 =
        2*(4*2^n+n-1)+5
      rw [Nat.sub_add_cancel hb]
    _ = 8*2^n+2*n+3 := by omega

private theorem signedZ_eq_ray (n j : Nat)
    (hn : 257≤n) (hj : j≤53) :
    signedZ n j = (2*rayState n j+5 : Int) := by
  have hsum := ray_sum n j hn hj
  have hsumI :
      (2*rayState n j+5 : Int) +
        ((2*((2*n+3)*2^j) : Nat) : Int) =
        8*(2:Int)^n+2*n+3 := by
    exact_mod_cast hsum
  have hterm :
      2*(2:Int)^j*(2*n+3:Int) =
        ((2*((2*n+3)*2^j) : Nat) : Int) := by
    push_cast
    simp [Int.add_assoc]
    ac_rfl
  have hpow : (2:Int)^(j+1)=2*(2:Int)^j := by
    rw [Int.pow_succ]
    exact Int.mul_comm _ _
  dsimp [signedZ]
  rw [hpow]
  push_cast
  rw [hterm]
  omega

/-- Every surviving fatal index has exactly one even ray depth among
    0,2,...,52 at which the signed ray numerator is divisible by 81. -/
theorem unique_early_tthree_ray_index (n : Nat)
    (hn : 257≤n) (hsector : n%6=4 ∨ n%6=5) :
    ∃ j, j≤52 ∧ j%2=0 ∧
      ∀ j', j'<54 →
        (((3:Int)^4 ∣ signedZ n j') ↔ j'=j) := by
  let j := depthResidue n 3
  have hjlt : j<54 := by
    simpa [j, depthPeriod] using depthResidue_lt n 3
  have hjEven : j%2=0 := by
    simpa [j] using depthResidue_even n 3
  have hj52 : j≤52 := by omega
  have huniq :
      ∀ j', j'<54 →
        (((3:Int)^4 ∣ signedZ n j') ↔ j'=j) := by
    intro j' hj'
    have hperiod : j'<depthPeriod 3 := by
      simpa [depthPeriod] using hj'
    have h := depthResidue_unique_in_period n 3 j' hsector hperiod
    simpa [j] using h
  exact ⟨j,hj52,hjEven,huniq⟩

/-- The all-index Hensel selector feeds the already source-proved t=3
    reset-parent construction. Every surviving original #746 fatal
    target therefore has a genuine third-valuation parent in its first
    54 canonical even-ray states. This is a necessary-fork theorem,
    not a blank-root reachability or nonhalting conclusion. -/
theorem every_surviving_gate_has_early_tthree_parent (n : Nat)
    (hn : 257≤n) (hsector : n%6=4 ∨ n%6=5) :
    ∃ j d h,
      j≤52 ∧ j%2=0 ∧
      (∀ j', j'<54 →
        (((3:Int)^4 ∣ signedZ n j') ↔ j'=j)) ∧
      2*rayState n j+5=81*d ∧
      d%2=1 ∧
      6*2^(n-3)+1≤8*d ∧
      8*d≤8*2^(n-3)-1 ∧
      16*d=2^n+h+n+2 ∧
      ResetParent h (rayState n j) := by
  obtain ⟨j,hj52,hjEven,huniq⟩ :=
    unique_early_tthree_ray_index n hn hsector
  let X := 2*rayState n j+5
  let z := 2*((2*n+3)*2^j)
  have hsum := ray_sum n j hn (by omega)
  have hXeq : X+z=8*2^n+2*n+3 := by
    simpa [X,z] using hsum
  have hcj := c_mul_pow_bound52 n j hn hj52
  have hmul : 2*((2*n+3)*2^j)<2*2^(n-9) :=
    Nat.mul_lt_mul_of_pos_left hcj (by decide : 0<2)
  have hzsmall : z<2^(n-8) := by
    have hpow : 2*2^(n-9)=2^(n-8) := by
      rw [show n-8=(n-9)+1 by omega, Nat.pow_succ]
    dsimp [z]
    calc
      2*((2*n+3)*2^j) = 2*((2*n+3)*2^j) := rfl
      _ < 2*2^(n-9) := hmul
      _ = 2^(n-8) := hpow
  have hmul256 : 256*z<256*2^(n-8) :=
    Nat.mul_lt_mul_of_pos_left hzsmall (by decide : 0<256)
  have hpow256 : 256*2^(n-8)=2^n := by
    have h256 : 256=2^8 := by decide
    calc
      256*2^(n-8) = 2^8*2^(n-8) := by rw [h256]
      _ = 2^(8+(n-8)) := by rw [←Nat.pow_add]
      _ = 2^n := by congr 1; omega
  have h256z :256*z<2^n := by
    calc
      256*z <256*2^(n-8) := hmul256
      _ =2^n := hpow256
  have hzpos :0<z := by
    dsimp [z]
    have hpowpos :0<2^j := Nat.pow_pos (by decide : 0<(2:Nat))
    omega
  have hXlow :511*2^n<64*X := by omega
  have hXhigh :X<8*2^n+2*n+3 := by omega
  have hSigned :signedZ n j=(X:Int) := by
    simpa [X] using signedZ_eq_ray n j hn (by omega)
  have hdivI : (81:Int)∣(X:Int) := by
    have hpow : (3:Int)^4=81 := by decide
    have hdiv : (3:Int)^4∣signedZ n j :=
      (huniq j (by omega)).2 rfl
    rw [←hpow, ←hSigned]
    exact hdiv
  have hdivNat :81∣X := by exact_mod_cast hdivI
  obtain ⟨d,hd⟩ := hdivNat
  have hXodd :X%2=1 := by simp [X]
  have hdodd :d%2=1 := by
    rw [hd,Nat.mul_mod] at hXodd
    simp at hXodd
    omega
  have hbig :16*n+256<2^n := pow_big n hn
  have hparentPos :2^n+n+2≤16*d := by
    have hmul :511*2^n<64*(81*d) := by simpa [hd] using hXlow
    omega
  let h :=16*d-2^n-n-2
  have hparent :16*d=2^n+h+n+2 := by dsimp [h]; omega
  have hp8 :2^n=8*2^(n-3) := by
    calc
      2^n=2^((n-3)+3) := by congr 1; omega
      _=2^(n-3)*2^3 := by rw [Nat.pow_add]
      _=8*2^(n-3) := by
        rw [show (2:Nat)^3=8 by decide]
        exact Nat.mul_comm _ _
  have hbandLow :6*2^(n-3)+1≤8*d := by
    have hmul :511*2^n<64*(81*d) := by simpa [hd] using hXlow
    omega
  have hbandHigh :8*d≤8*2^(n-3)-1 := by
    rw [←hp8]
    omega
  have hsource :ResetParent h (rayState n j) :=
    high_window_tthree_actual_parent n (2^n) (rayState n j) d h
      hn rfl hbig
      (by simpa [hd] using hXlow)
      (by simpa [hd] using hXhigh)
      (by simpa [X] using hd)
      hdodd
      hparent
  exact ⟨j,d,h,hj52,hjEven,huniq,by simpa [X] using hd,
    hdodd,hbandLow,hbandHigh,hparent,hsource⟩

#print axioms unique_early_tthree_ray_index
#print axioms every_surviving_gate_has_early_tthree_parent

end CascadeAllGateThirdFork
