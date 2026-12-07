import DualFold
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 50000
namespace BB6.Agent2F321AlternatingBudget

/-- Multiply the original congruence by the Far modulus Q and eliminate
the trailing dyadic scale. This natural-number identity avoids
subtraction of the large leading term. -/
theorem dual_identity {Q B a H C P R L : Nat}
    (hB : B=a+1) (hH : H+16*Q=7*C*(Q+1)) :
    Q*((16+7*C*a)*P+R*a)+(H*P+Q*(L+R)+R)=
      (Q*B+1)*(7*C*P+R)+Q*L := by
  have hh := congrArg (fun x : Nat => x*P) hH
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hh
  rw [hB]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  rw [show Q*(16*P)=16*Q*P by ac_rfl,
    show Q*(7*C*a*P)=Q*a*(7*C*P) by ac_rfl,
    show Q*(R*a)=Q*a*R by ac_rfl,
    show 7*C*Q*P=Q*(7*C*P) by ac_rfl] at *
  omega

/-- Transfer a congruence through an exact complementary identity.
The result holds even when L exceeds the modulus. -/
theorem complementary_dvd {D N L Z W Q : Nat}
    (hmod : N%D=L%D) (he : Q*N+Z=D*W+Q*L) : D∣Z := by
  let R := L%D
  let v := N/D
  let w := L/D
  have hn := Nat.mod_add_div N D
  rw [hmod] at hn
  have hl := Nat.mod_add_div L D
  change R+D*v=N at hn
  change R+D*w=L at hl
  rw [←hn,←hl] at he
  simp only [Nat.mul_add] at he
  rw [show Q*(D*v)=D*(Q*v) by ac_rfl,
    show Q*(D*w)=D*(Q*w) by ac_rfl] at he
  have he' : D*(Q*v)+Z=D*(W+Q*w) := by rw [Nat.mul_add]; omega
  have hd : D∣D*(Q*v)+Z := ⟨W+Q*w,he'⟩
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right D (Q*v))).mpr hd

private theorem four_mod3 (r : Nat) : 4^r%3=1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

/-- Every arithmetic inverse congruence also has a complementary
signed-fold formulation with the entire Far run in its coefficient. -/
theorem dual_congruence {k b r C : Nat}
    (hr : 0<r) (hC : C=4∨C=5∨C=8)
    (hmod : ((16+7*C*(2^b-1))*2^(24*k+21)+42*r*(2^b-1))%
      (2^(b+2*r)-(2^b-1))=(42*k+44+7*b)%(2^(b+2*r)-(2^b-1))) :
    let Q := 4^r-1
    let H := (7*C-16)*Q+7*C
    let L0 := Q*(42*k+44+7*b+42*r)+42*r
    0<Q ∧ H≤60*Q ∧ H%3≠0 ∧ L0%3=0 ∧
      (Q*2^b+1)∣H*2^(24*k+21)+L0 := by
  let Q := 4^r-1
  let H := (7*C-16)*Q+7*C
  let L := 42*k+44+7*b
  let L0 := Q*(L+42*r)+42*r
  let a := 2^b-1
  let P := 2^(24*k+21)
  let B := 2^b
  let D := Q*B+1
  have hR : 4≤4^r := by
    have hh := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤r by omega)
    simpa using hh
  have hQ : 3≤Q := by dsimp [Q]; omega
  have hQ3 : Q%3=0 := by have := four_mod3 r; dsimp [Q]; omega
  have hC4 : 4≤C := by omega
  have hC8 : C≤8 := by omega
  have hHle : H≤60*Q := by
    have hh := Nat.mul_le_mul_right Q (show 7*C-16≤40 by omega)
    dsimp [H]
    omega
  have hH3 : H%3≠0 := by
    unfold H
    rw [Nat.add_mod,Nat.mul_mod (7*C-16) Q,hQ3]
    rcases hC with rfl|rfl|rfl <;> simp
  have hL3 : L0%3=0 := by
    unfold L0
    rw [Nat.add_mod,Nat.mul_mod Q (L+42*r),hQ3]
    omega
  have hB : B=a+1 := by
    have hh := Nat.two_pow_pos b
    dsimp [B,a]; omega
  have hH : H+16*Q=7*C*(Q+1) := by
    have h := congrArg (fun x : Nat => x*Q)
      (Nat.sub_add_cancel (show 16≤7*C by omega))
    rw [Nat.add_mul] at h
    unfold H
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hD : 2^(b+2*r)-(2^b-1)=D := by
    unfold D B Q
    rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^2=4 by decide]
    have h := congrArg (fun x : Nat => x*2^b) (Nat.sub_add_cancel (show 1≤4^r by omega))
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (4^r) (2^b)] at h
    have hp := Nat.two_pow_pos b
    omega
  rw [hD] at hmod
  change ((16+7*C*a)*P+42*r*a)%D=L%D at hmod
  have he := dual_identity (Q:=Q) (P:=P) (R:=42*r) (L:=L) hB hH
  rw [Nat.add_assoc (H*P)] at he
  have hd := complementary_dvd (D:=D) (N:=(16+7*C*a)*P+42*r*a)
    (L:=L) (Z:=H*P+L0) (W:=7*C*P+42*r) (Q:=Q) hmod he
  change 0<Q ∧ H≤60*Q ∧ H%3≠0 ∧ L0%3=0 ∧ D∣H*P+L0
  exact ⟨by omega,hHle,hH3,hL3,hd⟩

/-- The complementary bound on the trailing High length. Together
with the preceding near-power bound, it gives sublinear windows on
either run length whenever the other is held fixed. -/
theorem dual_tail_quadratic {k b r C j : Nat}
    (hb : 0<b) (hr : 0<r) (hbM : b≤24*k+21) (hrM : 2*r≤24*k+23)
    (hC : C=4∨C=5∨C=8) (hj : k+1≤2^j)
    (hmod : ((16+7*C*(2^b-1))*2^(24*k+21)+42*r*(2^b-1))%
      (2^(b+2*r)-(2^b-1))=(42*k+44+7*b)%(2^(b+2*r)-(2^b-1))) :
    b*b<2*r*(24*k+21)+(2*r+j+17)*b := by
  let Q := 4^r-1
  let H := (7*C-16)*Q+7*C
  let L0 := Q*(42*k+44+7*b+42*r)+42*r
  let m := 24*k+21
  let t := m/b
  obtain ⟨hQ,hHle,hH3,hL3,hd⟩ := dual_congruence hr hC hmod
  change 0<Q at hQ
  change H≤60*Q at hHle
  change H%3≠0 at hH3
  change L0%3=0 at hL3
  change (Q*2^b+1)∣H*2^m+L0 at hd
  have hfold := dual_folded_trailing_bound hb hQ hHle hH3 hL3 hd
  change 2^b≤60+32*Q^t*L0 at hfold
  have hL : L0≤2048*Q*(k+1) := by
    have h1 := Nat.mul_le_mul_right (42*r) (show 1≤Q by omega)
    rw [Nat.one_mul] at h1
    have h2 := Nat.mul_le_mul_left Q
      (show 42*k+44+7*b+42*r+42*r≤2048*(k+1) by omega)
    rw [Nat.mul_add,show Q*(2048*(k+1))=2048*Q*(k+1) by ac_rfl] at h2
    dsimp [L0]
    omega
  have hbound := Nat.mul_le_mul_left (32*Q^t) hL
  rw [show 32*Q^t*(2048*Q*(k+1))=65536*Q^(t+1)*(k+1) by
    rw [Nat.pow_succ]; calc
      32*Q^t*(2048*Q*(k+1))=32*2048*(Q^t*Q)*(k+1) := by ac_rfl
      _=65536*(Q^t*Q)*(k+1) := rfl] at hbound
  have hQpow : Q≤2^(2*r) := by unfold Q; rw [Nat.pow_mul,show (2:Nat)^2=4 by decide]; omega
  have hp := Nat.pow_le_pow_left hQpow (t+1)
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 65536 hp) hj
  have he : 65536*(2^(2*r))^(t+1)*2^j=2^(16+2*r*(t+1)+j) := by
    rw [←Nat.pow_mul,show (65536:Nat)=2^16 by decide,←Nat.pow_add,←Nat.pow_add]
  rw [he] at hprod
  have hsum : 2^b≤60+2^(16+2*r*(t+1)+j) := by omega
  have hbig : 60<2^(16+2*r*(t+1)+j) := by
    have h := Nat.pow_le_pow_right (by decide : 0<2)
      (show 16≤16+2*r*(t+1)+j by omega)
    change 65536≤2^(16+2*r*(t+1)+j) at h
    omega
  have hbexp : b<17+2*r*(t+1)+j := by
    by_cases h : b<17+2*r*(t+1)+j
    · exact h
    exfalso
    have hh := Nat.pow_le_pow_right (by decide : 0<2)
      (show (16+2*r*(t+1)+j)+1≤b by omega)
    rw [Nat.pow_succ] at hh
    omega
  rw [Nat.mul_add,Nat.mul_one] at hbexp
  have h1 : b<2*r*t+(2*r+j+17) := by omega
  have h2 := Nat.mul_lt_mul_of_pos_right h1 hb
  rw [Nat.add_mul,show 2*r*t*b=2*r*(b*t) by ac_rfl] at h2
  have ht : b*t≤m := by
    have hh := Nat.mod_add_div m b
    change m%b+b*t=m at hh
    omega
  have h3 := Nat.mul_le_mul_left (2*r) ht
  change b*b<2*r*m+(2*r+j+17)*b
  omega

#print axioms dual_identity
#print axioms complementary_dvd
#print axioms dual_congruence
#print axioms dual_tail_quadratic
end BB6.Agent2F321AlternatingBudget
