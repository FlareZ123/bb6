import Std

namespace H023.Frontier

/-- A direct distinguished gate hitting a completed historical O block
cannot terminate its C-contact counter before the first full reset.
`N=3^(s+2)`, `J` is the current distinguished index, `Jb` is the
historical O block's distinguished successor, and `W` its right frontier.
The theorem deliberately needs only the indicated arithmetic relations. -/
theorem direct_C_must_reset (N J s d k Jb W m : Nat)
    (hN : N = J+s+10+d)
    (hk : 2*k+3*d+9=2*N)
    (hm : Jb=W+d+m+3)
    (hprev : Jb≤J) :
    m+2<k := by omega

/-- After that first reset, `L=r'+1` and `T=j'+L`. These two
integers completely parameterize all further resets. -/
theorem direct_C_first_reset (N J s d k Jb W m P p r j : Nat)
    (hN : N=J+s+10+d) (hk : 2*k+3*d+9=2*N)
    (hm : Jb=W+d+m+3) (hprev : Jb≤J)
    (hP : Jb=2*P+4) (hmr : m=2*r+1)
    (hp : p+m=P+2) (hj : k=j+3) :
    let j1 := j-(2*r+1)
    let L := p+3*r+2
    j>2*r ∧ 2*L+d+W+2=2*Jb ∧
    2*(j1+L)+2*d+11=2*N+W := by
  have hreset := direct_C_must_reset N J s d k Jb W m hN hk hm hprev
  dsimp
  omega

/-- Normalized counter recurrence: a reset multiplies `r+1` by
three, while `j+(r+1)` increases by one. -/
theorem normalized_reset (T L j r e : Nat)
    (hj : j+L*3^e=T+e) (hr : r+1=L*3^e)
    (h : j>2*r) :
    (j-(2*r+1))+L*3^(e+1)=T+(e+1) ∧
    (3*r+2)+1=L*3^(e+1) := by
  rw [Nat.pow_succ,← Nat.mul_assoc]
  omega

theorem normalized_stop (T L j r e : Nat)
    (hj : j+L*3^e=T+e) (hr : r+1=L*3^e) :
    j≤2*r ↔ T+e+2≤3*(L*3^e) := by omega

/-- A historical O block has `Jb=W+d+m+3 ≤ J`.
The normalized counter's odd-terminal or equality branch jumps
past the current scale, not to another direct gate at that scale. -/
theorem C_odd_exit_above_scale (N J s d Jb W m T X e Jnext : Nat)
    (hN : N=J+s+10+d) (hm : Jb=W+d+m+3)
    (hprev : Jb≤J)
    (hT : 2*T+2*d+11=2*N+W)
    (hstop : T+e+2≤3*X)
    (hnext : Jnext=3+T+e+3*X) :
    N<Jnext := by omega

theorem C_equal_exit_above_scale (N J s d Jb W m T X e Jnext : Nat)
    (hN : N=J+s+10+d) (hm : Jb=W+d+m+3)
    (hprev : Jb≤J)
    (hT : 2*T+2*d+11=2*N+W)
    (hstop : T+e+2=3*X)
    (hnext : Jnext=12*X+2) :
    N<Jnext := by omega

/-- For the remaining safe-even branch with `e` additional resets,
the successor direct depth on the same level is affine.  `a=3^(e+1)`.
The expanded equality uses only nonnegative quantities, even when
the signed affine intercept is negative. -/
theorem C_same_level_affine (N J s d dnext Jb W T L e a Jnext : Nat)
    (hN : N=J+s+10+d)
    (hL : 2*L+d+W+2=2*Jb)
    (hT : 2*T+2*d+11=2*N+W)
    (ha : a=3^(e+1))
    (hnext : 2*Jnext=2+T+e+3*(L*3^e))
    (hdnext : N=Jnext+s+10+dnext) :
    4*dnext+2*a*Jb+W+4*s+33+2*e =
      2*N+(a+2)*d+a*W+2*a := by
  have hL' := congrArg (fun x : Nat => a*x) hL
  change a*(2*L+d+W+2)=a*(2*Jb) at hL'
  simp only [Nat.mul_add, Nat.mul_left_comm a 2] at hL'
  rw [Nat.mul_comm a 2] at hL'
  have ha' : a*L=3*(L*3^e) := by
    rw [ha,Nat.pow_succ]
    ac_rfl
  rw [Nat.mul_assoc 2 a Jb, Nat.add_mul a 2 d]
  rw [← ha'] at hnext
  omega

/-- On one historical O block at a fixed scale, the minimum additional
reset count cannot increase when the requested depth decreases.  This
is the threshold monotonicity needed to group the C maps into phases.
The two inputs use the same Jb and W, so decreasing depth by `2*h`
increases L by h and T by 2*h. -/
theorem C_stop_threshold_monotone (T L e h a : Nat)
    (ha : 3≤a)
    (hstop : T+e+2≤a*L) :
    (T+2*h)+e+2≤a*(L+h) := by
  have hh : 3*h≤a*h := Nat.mul_le_mul_right h ha
  rw [Nat.mul_add]
  omega

/-- Fixed-reset-count repeated C contacts: with `a` odd and `a≥3`,
the gap from the affine fixed point multiplies by `(a+2)/4`.
We use a nonnegative A and require the depths to lie below it. -/
theorem C_gap_step (a A d dnext : Nat)
    (ha : 3≤a)
    (h : 4*dnext+A=(a+2)*d)
    (_hb : (a-2)*d≤A) (hbnext : (a-2)*dnext≤A) :
    4*(A-(a-2)*dnext)=(a+2)*(A-(a-2)*d) := by
  have he : a-2+4=a+2 := by omega
  have h0 := congrArg (fun x : Nat => (a-2)*x) h
  simp only [Nat.mul_add, Nat.mul_left_comm (a-2) 4,
    Nat.mul_left_comm (a-2) (a+2)] at h0
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  have h1 : (a+2)*A=(a-2)*A+4*A := by
    rw [← he,Nat.add_mul]
  omega

theorem C_gap_iterate (b : Nat) (x : Nat → Nat) (n : Nat)
    (h : ∀ i<n, 4*x (i+1)=b*x i) :
    4^n*x n=b^n*x 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    calc
      4^(n+1)*x (n+1) = 4^n*(4*x (n+1)) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ = 4^n*(b*x n) := by rw [h n (by omega)]
      _ = b*(4^n*x n) := by ac_rfl
      _ = b*(b^n*x 0) := by rw [hn]
      _ = b^(n+1)*x 0 := by rw [Nat.pow_succ]; ac_rfl

/-- All repeated fixed-reset C maps with eligible endpoint satisfy
an exponentially strengthening divisibility condition on the initial
gap.  Odd `b=a+2` is the only coprimality assumption. -/
theorem C_gap_dvd (b : Nat) (x : Nat → Nat) (n : Nat)
    (h : ∀ i<n, 4*x (i+1)=b*x i)
    (hcop : Nat.Coprime 4 b) (h4 : x n %4=0) :
    4^(n+1) ∣ x 0 := by
  have hd : 4^(n+1) ∣ 4^n*x n := by
    rw [Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h4)
  rw [C_gap_iterate b x n h] at hd
  exact (hcop.pow (n+1) n).dvd_of_dvd_mul_left hd

theorem C_gap_run_bound (b : Nat) (x : Nat → Nat) (n : Nat)
    (h : ∀ i<n, 4*x (i+1)=b*x i)
    (hcop : Nat.Coprime 4 b) (h4 : x n %4=0)
    (hp : 0<x 0) :
    2*(n+1)≤(x 0).log2 := by
  have hd := Nat.le_of_dvd hp (C_gap_dvd b x n h hcop h4)
  have he : 4^(n+1)=2^(2*(n+1)) := by rw [Nat.pow_mul]
  rw [he] at hd
  exact (Nat.le_log2 (by omega)).2 hd

#print axioms direct_C_must_reset
#print axioms direct_C_first_reset
#print axioms normalized_reset
#print axioms normalized_stop
#print axioms C_odd_exit_above_scale
#print axioms C_equal_exit_above_scale
#print axioms C_same_level_affine
#print axioms C_stop_threshold_monotone
#print axioms C_gap_step
#print axioms C_gap_run_bound

/-- Same-scale return necessarily decreases its prospective gate depth,
by at least the history-dependent offset.  This uses only the normalized
terminal inequality, not any empirical growth estimate. -/
theorem C_same_level_depth_drop (N J s d dnext W T X e Jnext : Nat)
    (hN : N=J+s+10+d)
    (hT : 2*T+2*d+11=2*N+W)
    (hstop : T+e+2≤3*X)
    (hnext : 2*Jnext=2+T+e+3*X)
    (hdnext : N=Jnext+s+10+dnext) :
    dnext<d ∧ 2*dnext+2*s+W+13+2*e≤2*d := by omega

theorem affine_intercept_gap (a d dnext B C : Nat)
    (ha : 3≤a) (h : 4*dnext+C=(a+2)*d+B)
    (hdec : dnext<d) :
    B<C ∧ 4*dnext+(C-B)=(a+2)*d ∧
      (a-2)*d<C-B ∧ C-B-(a-2)*d=4*(d-dnext) := by
  have he : (a+2)*d=(a-2)*d+4*d := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

theorem pow3_even_mod4 (e : Nat) (he : e%2=0) :
    3^(e+1)%4=3 := by
  rw [show e=2*(e/2) by omega,Nat.pow_succ,Nat.pow_mul]
  have hh : (3^2)^(e/2)%4=1 := by
    rw [Nat.pow_mod]
    change 1^(e/2)%4=1
    simp
  rw [Nat.mul_mod,hh]

theorem C_intercept_mod4 (N Jb W s e a A : Nat)
    (hA : A+2*N+a*W+2*a = 2*a*Jb+W+4*s+33+2*e)
    (hN : N%2=1) (hJb : Jb%2=0) (hW : W%4=1)
    (he : e%2=0) (ha : a%4=3) :
    A%4=3 := by
  have h1 : (2*a*Jb)%4=0 := by
    rw [show Jb=2*(Jb/2) by omega]
    have h : 2*a*(2*(Jb/2))=4*(a*(Jb/2)) := by
      calc
        2*a*(2*(Jb/2)) = (2*2)*(a*(Jb/2)) := by ac_rfl
        _ = _ := rfl
    rw [h]
    exact Nat.mul_mod_right 4 _
  have h2 : (a*W)%4=3 := by rw [Nat.mul_mod,ha,hW]
  have h3 : (2*a)%4=2 := by rw [Nat.mul_mod,ha]
  omega

theorem C_eligible_gap_mod4 (a A d : Nat)
    (ha : a%4=3) (hA : A%4=3) (hd : d%4=3)
    (hb : (a-2)*d≤A) :
    (A-(a-2)*d)%4=0 := by
  have ham : (a-2)%4=1 := by omega
  have h : ((a-2)*d)%4=3 := by rw [Nat.mul_mod,ham,hd]
  omega

theorem C_affine_run_bound (a A : Nat) (d : Nat → Nat) (n : Nat)
    (ha : 3≤a) (ha4 : a%4=3) (hA : A%4=3)
    (h : ∀ i<n, 4*d (i+1)+A=(a+2)*d i)
    (hb : ∀ i≤n, (a-2)*d i≤A)
    (hd : d n %4=3) (hpos : (a-2)*d 0<A) :
    2*(n+1)≤(A-(a-2)*d 0).log2 := by
  let x := fun i => A-(a-2)*d i
  have hg : ∀ i<n, 4*x (i+1)=(a+2)*x i :=
    fun i hi => C_gap_step a A (d i) (d (i+1)) ha (h i hi)
      (hb i (by omega)) (hb (i+1) (by omega))
  have hc : Nat.Coprime 4 (a+2) := by
    change Nat.gcd 4 (a+2)=1
    rw [Nat.gcd_rec]
    have h1 : (a+2)%4=1 := by omega
    rw [h1]
    decide
  exact C_gap_run_bound (a+2) x n hg hc
    (C_eligible_gap_mod4 a A (d n) ha4 hA hd (hb n (by omega))) (by dsimp [x]; omega)

#print axioms C_same_level_depth_drop
#print axioms affine_intercept_gap
#print axioms C_intercept_mod4
#print axioms C_affine_run_bound
end H023.Frontier
