import SourceCounter
import Lean.Elab.Tactic.Omega

namespace BB6.F321TwoFar
set_option maxHeartbeats 400000
open BB6.Agent31F321Density

/-- A literal block of High transitions, including its guards. -/
inductive HighBlock : Nat → Nat → Nat → Nat → Nat → Prop where
 | nil (a d : Nat) : HighBlock 0 a d a d
 | cons {n a d A D : Nat} (g : d+2≤a)
     (tail : HighBlock n (a-d-2) (2*d+3) A D) :
     HighBlock (n+1) a d A D

theorem highBlock_balance {n a d A D : Nat} (h : HighBlock n a d A D) :
    D+3 = 2^n*(d+3) ∧ A+D = a+d+n := by
  induction h with
  | nil a d => simp
  | @cons n a d A D g tail ih =>
    rcases ih with ⟨hv,hx⟩
    constructor
    · rw [Nat.pow_succ, Nat.mul_assoc]
      have h : 2*d+3+3 = 2*(d+3) := by omega
      rw [←h]; exact hv
    · omega

/-- Far transition with a genuinely interior output (second coordinate >=3). -/
def InteriorFar (a d A D : Nat) : Prop :=
  a<d ∧ 3*a+1≤d ∧ A=4*a+6 ∧ D=d-3*a ∧ 3≤D

theorem interiorFar_source {a d A D : Nat} (h : InteriorFar a d A D) :
    CounterMove a d A D := by
  rcases h with ⟨h1,h2,rfl,rfl,h3⟩
  exact CounterMove.far a d h1 h2

theorem interiorFar_balance {a d A D : Nat} (h : InteriorFar a d A D) :
    A+D=a+d+6 ∧ d+3=D+3+3*a ∧ A=4*a+6 ∧ 6≤D+3 := by
  rcases h with ⟨h1,h2,h3,h4,h5⟩
  omega

private theorem twoPow_ge (n : Nat) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem twoPow_mod3 (n : Nat) : 2^n%3=1 ∨ 2^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private theorem scaleLarge (k : Nat) : 42*k+58 < 2^(24*k+21) := by
  have hp := twoPow_ge k
  have he : k+21≤24*k+21 := by omega
  have hm := Nat.pow_le_pow_right (by decide : 0<2) he
  rw [Nat.pow_add, show (2:Nat)^21=2097152 by decide] at hm
  omega

private theorem shiftSmall (k : Nat) : 7*(12+2*(24*k+21)) < 2*2^(24*k+21) := by
  have hp := twoPow_ge k
  have he : k+21≤24*k+21 := by omega
  have hm := Nat.pow_le_pow_right (by decide : 0<2) he
  rw [Nat.pow_add, show (2:Nat)^21=2097152 by decide] at hm
  omega

/-- The first post-Far shifted counter is nonzero modulo 3. -/
theorem firstFar_nonzero3 {h c W z a : Nat}
    (hc : c=1∨c=2) (hW : W=2^h*(c+3)) (hz : W=z+3*a) : z%3≠0 := by
  have hp := twoPow_mod3 h
  have hwm : W%3 ≠ 0 := by
    rw [hW,Nat.mul_mod]
    rcases hc with hc | hc <;> rw [hc] <;>
      rcases hp with hp | hp <;> rw [hp] <;> decide
  omega

/-- Necessary modular exclusion after two interior Far transitions. The two
    trailing High lengths cannot have large sum and large final block. -/
theorem trailing_congruence_exclusion {k h b t W z V A : Nat}
    (hh : 24*k+21≤h) (ht : t≤24*k+21)
    (hW : W=2^h*(4) ∨ W=2^h*(5))
    (hz : z%3≠0) (hV : ∃ y, V=2^t*y)
    (hA : 7*A+42*k+58=16*2^(24*k+21))
    (hbalance : 3*A+z+3*V=4*W+3*(12+b+t))
    (hsize : 7*(2^b*z)<64*2^(24*k+21)) :
    b+t < 24*k+27 ∨ 2^t ≤ 126*k+426+21*(b+t) := by
  let m := 24*k+21
  let T := 2^t
  let L := 126*k+426+21*(b+t)
  by_cases hs : b+t < 24*k+27
  · exact Or.inl hs
  by_cases hl : 2^t ≤ 126*k+426+21*(b+t)
  · exact Or.inr hl
  exfalso
  have hsum : m+6≤b+t := by omega
  have hpow : 64*2^m≤2^b*T := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) hsum
    rw [show 2^(m+6)=64*2^m by rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm],
        show 2^(b+t)=2^b*T by exact Nat.pow_add 2 b t] at hh
    exact hh
  have hsmall : 7*z<T := by
    have hx : 2^b*(7*z)<2^b*T := by
      have he : 2^b*(7*z)=7*(2^b*z) := by rw [←Nat.mul_assoc,Nat.mul_comm (2^b) 7,Nat.mul_assoc]
      rw [he]
      exact Nat.lt_of_lt_of_le hsize hpow
    exact Nat.lt_of_mul_lt_mul_left hx
  have hL : L<T := Nat.lt_of_not_ge hl
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le ht
  have hP : 2^m=T*2^j := by
    change 2^(24*k+21)=2^t*2^j
    rw [hj,Nat.pow_add]
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show t≤h from by omega)
  have hWd : ∃ q, W=T*q := by
    rcases hW with hW | hW
    · refine ⟨2^i*4,?_⟩
      rw [hW,hi,Nat.pow_add,Nat.mul_assoc]
    · refine ⟨2^i*5,?_⟩
      rw [hW,hi,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨q,hq⟩ := hWd
  obtain ⟨y,hy⟩ := hV
  have he : 7*z+21*V+48*2^m=28*W+L := by
    dsimp [m,L]
    omega
  rw [hy,hq,hP] at he
  have commute (a b : Nat) : a*(T*b)=T*(a*b) := by
    rw [←Nat.mul_assoc,Nat.mul_comm a T,Nat.mul_assoc]
  rw [commute 21 y, commute 48 (2^j), commute 28 q] at he
  have he' : T*(21*y+48*2^j)+7*z=T*(28*q)+L := by
    rw [Nat.mul_add]
    omega
  have hm' := congrArg (fun n : Nat => n%T) he'
  have hzL : 7*z=L := by
    simpa only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt hL] using hm'
  dsimp [L] at hzL
  omega

/-- A shifted second counter at least six cannot be doubled more than m
    times within the dangerous feeder's rank budget. -/
private theorem high_exp_bound {m b z : Nat} (hz : 6≤z)
    (hs : 7*(2^b*z)<64*2^m) : b≤m := by
  by_cases hb : b≤m
  · exact hb
  exfalso
  have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤b by omega)
  rw [Nat.pow_succ] at hp
  have hx := Nat.mul_le_mul hp hz
  have he : 2^m*2*6=12*2^m := by rw [Nat.mul_assoc,show (2:Nat)*6=12 by decide,Nat.mul_comm]
  rw [he] at hx
  omega

private theorem initial_high_bounds {k c h W a d A D b t : Nat}
    (hc : c=1∨c=2) (hW : W=2^h*(c+3)) (hWd : W=d+3)
    (hfar : 3*a+1≤d) (hb : b≤24*k+21) (ht : t≤24*k+21)
    (hA : 7*A+42*k+58=16*2^(24*k+21))
    (hD : A+1≤D ∧ D≤3*A+1)
    (hrank : A+D=a+d+12+b+t) :
    (c=1 ∧ (h=24*k+21 ∨ h=24*k+22)) ∨ (c=2 ∧ h=24*k+21) := by
  let m := 24*k+21
  let P := 2^m
  change 7*A+42*k+58=16*P at hA
  change b≤m at hb
  change t≤m at ht
  have hpl : 42*k+58<P := scaleLarge k
  have hsh : 7*(12+2*m)<2*P := shiftSmall k
  have hlow : 28*P<7*(a+d+5) := by omega
  have hhigh : 7*W<64*P := by omega
  have hl : m≤h := by
    by_cases hh : m≤h
    · exact hh
    exfalso
    have hp := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤m by omega)
    rw [Nat.pow_succ] at hp
    change 2^h*2≤P at hp
    rcases hc with hc | hc
    · rw [hc] at hW
      change W=2^h*4 at hW
      omega
    · rw [hc] at hW
      change W=2^h*5 at hW
      omega
  rcases hc with hc | hc
  · left
    refine ⟨hc,?_⟩
    have hu : h≤m+1 := by
      by_cases hh : h≤m+1
      · exact hh
      exfalso
      have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+2≤h by omega)
      rw [Nat.pow_add,show (2:Nat)^2=4 by decide] at hp
      change P*4≤2^h at hp
      rw [hc] at hW
      change W=2^h*4 at hW
      omega
    omega
  · right
    refine ⟨hc,?_⟩
    have hu : h≤m := by
      by_cases hh : h≤m
      · exact hh
      exfalso
      have hp := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤h by omega)
      rw [Nat.pow_succ] at hp
      change P*2≤2^h at hp
      rw [hc] at hW
      change W=2^h*5 at hW
      omega
    omega

private theorem nonEqual_small_boundary {A D R C : Nat} (hf : CounterMove A D R C)
    (hc : C=1) (hne : A≠D) : R=4*A+6 ∧ A+1≤D ∧ D≤3*A+1 := by
  cases hf <;> omega

/-- A complete two-Far feeder (excluding Equal at the final boundary).
    The exact source guards are retained. The first anchor may be arbitrary;
    no blank-root reachability assumption is used. -/
theorem two_far_feeder {k r c h b t a0 d0 a1 d1 a2 d2 a3 d3 A D R : Nat}
    (hc : c=1∨c=2)
    (h0 : HighBlock h r c a0 d0)
    (f0 : InteriorFar a0 d0 a1 d1)
    (h1 : HighBlock b a1 d1 a2 d2)
    (f1 : InteriorFar a2 d2 a3 d3)
    (h2 : HighBlock t a3 d3 A D)
    (hf : CounterMove A D R 1) (hne : A≠D)
    (hdanger : 7*R+168*k+190=2^(24*k+27)) :
    b≤24*k+21 ∧ t≤24*k+21 ∧
    ((c=1 ∧ (h=24*k+21 ∨ h=24*k+22)) ∨ (c=2 ∧ h=24*k+21)) ∧
    (b+t<24*k+27 ∨ 2^t≤126*k+426+21*(b+t)) ∧
    ∃ W z y : Nat, W=2^h*(c+3) ∧ 6≤z ∧ 6≤y ∧
      y+4*W+18+3*b=(4*2^b+1)*z ∧
      3*A+z+3*(2^t*y)=4*W+36+3*b+3*t ∧
      3*r+z+3*(h+c+3)=4*W := by
  obtain ⟨v0,x0⟩ := highBlock_balance h0
  obtain ⟨xf0,vf0,af0,zlo⟩ := interiorFar_balance f0
  obtain ⟨v1,x1⟩ := highBlock_balance h1
  obtain ⟨xf1,vf1,af1,ylo⟩ := interiorFar_balance f1
  obtain ⟨v2,x2⟩ := highBlock_balance h2
  have hfd := nonEqual_small_boundary hf rfl hne
  rcases hfd with ⟨hR,hDlo,hDhi⟩
  let m := 24*k+21
  let P := 2^m
  let W := d0+3
  let z := d1+3
  let y := d3+3
  let V := D+3
  have hpow : 2^(24*k+27)=64*P := by
    change 2^(m+6)=64*2^m
    rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm]
  rw [hpow] at hdanger
  have hA : 7*A+42*k+58=16*P := by omega
  have hsizeB : 7*(2^b*z)<64*P := by
    change d2+3=2^b*z at v1
    omega
  have hsizeT : 7*(2^t*y)<64*P := by
    change V=2^t*y at v2
    omega
  have hb : b≤m := high_exp_bound zlo hsizeB
  have ht : t≤m := high_exp_bound ylo hsizeT
  have hlead := initial_high_bounds hc v0 (rfl : W=d0+3) f0.2.1 hb ht hA
    ⟨hDlo,hDhi⟩ (by omega : A+D=a0+d0+12+b+t)
  have hhm : m≤h := by rcases hlead with hlead | hlead <;> omega
  have hW : W=2^h*4 ∨ W=2^h*5 := by
    rcases hc with hc | hc
    · left; simpa [hc] using v0
    · right; simpa [hc] using v0
  have hzmod := firstFar_nonzero3 hc v0 vf0
  have hbal : 3*A+z+3*V=4*W+3*(12+b+t) := by omega
  have htr := trailing_congruence_exclusion hhm ht hW hzmod ⟨y,v2⟩ hA hbal hsizeB
  refine ⟨hb,ht,hlead,htr,W,z,y,v0,zlo,ylo,?_,?_,?_⟩
  · rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←v1]
    omega
  · rw [←v2]
    omega
  · omega

/-- Exact division identity: the shifted counter z is determined by
    the two-Far word and its target first coordinate. -/
theorem inverse_identity {M T K B A z y : Nat}
    (hy : y+K=M*z) (hz : 3*A+z+3*T*y=B) :
    (1+3*T*M)*z+3*A=B+3*T*K := by
  have h := congrArg (fun n : Nat => (3*T)*n) hy
  rw [Nat.mul_add,←Nat.mul_assoc] at h
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem inverse_unique {M T K B A z y z' y' : Nat}
    (hy : y+K=M*z) (hz : 3*A+z+3*T*y=B)
    (hy' : y'+K=M*z') (hz' : 3*A+z'+3*T*y'=B) : z=z' ∧ y=y' := by
  have h := inverse_identity hy hz
  have h' := inverse_identity hy' hz'
  have hp : (1+3*T*M)*z=(1+3*T*M)*z' := by omega
  have he := Nat.eq_of_mul_eq_mul_left (show 0<1+3*T*M by omega) hp
  subst z'
  exact ⟨rfl,by omega⟩

/-- Root parity further filters the exponents. The first counter r need
    only satisfy the known positive-time anchor condition r even. -/
theorem two_far_parity {k r c h b t a0 d0 a1 d1 a2 d2 a3 d3 A D R : Nat}
    (hc : c=1∨c=2) (hr : r%2=0)
    (h0 : HighBlock h r c a0 d0)
    (f0 : InteriorFar a0 d0 a1 d1)
    (h1 : HighBlock b a1 d1 a2 d2)
    (f1 : InteriorFar a2 d2 a3 d3)
    (h2 : HighBlock t a3 d3 A D)
    (hf : CounterMove A D R 1) (hne : A≠D)
    (hdanger : 7*R+168*k+190=2^(24*k+27)) :
    (t>0 → (b+t)%2=(h+c+3)%2) ∧
    (t=0 → k%2=0) ∧ (b=0 → t=0 → k%8=2) := by
  obtain ⟨_,_,_,_,W,z,y,hW,hz,hy,hEq1,hEq2,hEq3⟩ :=
    two_far_feeder hc h0 f0 h1 f1 h2 hf hne hdanger
  have hR := (nonEqual_small_boundary hf rfl hne).1
  have hpow : 2^(24*k+27)=64*2^(24*k+21) := by
    rw [show 24*k+27=(24*k+21)+6 by omega,Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm]
  rw [hpow] at hdanger
  have hA : 7*A+42*k+58=16*2^(24*k+21) := by omega
  constructor
  · intro ht
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 1≤t by omega)
    have hE : 2^t*y=2*(2^j*y) := by rw [hj,Nat.pow_add,Nat.pow_one,Nat.mul_assoc]
    rw [hE] at hEq2
    omega
  constructor
  · intro ht
    subst t
    cases h2
    have hfa := (interiorFar_balance f1).2.2.1
    omega
  · intro hb ht
    subst b
    subst t
    cases h1
    cases h2
    have hfa0 := (interiorFar_balance f0).2.2.1
    have hfa1 := (interiorFar_balance f1).2.2.1
    omega

#print axioms inverse_identity
#print axioms inverse_unique
#print axioms two_far_parity
#print axioms two_far_feeder
#print axioms highBlock_balance
#print axioms interiorFar_source
#print axioms trailing_congruence_exclusion
end BB6.F321TwoFar
