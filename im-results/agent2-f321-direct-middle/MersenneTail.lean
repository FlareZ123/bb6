import OneTailArithmetic
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget
open BB6.Agent2F321Monotone

private theorem mersenne_power {m q : Nat} (hq : 2≤q) :
    2^m%(2^q-1)=2^(m%q)%(2^q-1) := by
  let D := 2^q-1
  have hp := Nat.pow_le_pow_right (by decide : 0<2) hq
  have hD : 1<D := by dsimp [D]; omega
  have he : 2^q=D+1 := by dsimp [D]; omega
  have hmod : 2^q%D=1 := by rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt hD]
  have hsplit : 2^m=2^(m%q)*(2^q)^(m/q) := by
    rw [←Nat.pow_mul,←Nat.pow_add,Nat.mod_add_div]
  change 2^m%D=2^(m%q)%D
  rw [hsplit,Nat.mul_mod (2^(m%q)) ((2^q)^(m/q)) D,
    Nat.pow_mod (2^q) (m/q) D,hmod,Nat.one_pow,Nat.mod_eq_of_lt hD,
    Nat.mul_one,Nat.mod_mod]

private theorem bounded_mod_contradiction {q s k r : Nat}
    (hq : 6≤q) (hs : s<q)
    (hbig : 42*k+42*r+80<2^(q-6))
    (hmod : (44*2^s+42*r)%(2^q-1)=(42*k+51)%(2^q-1)) : False := by
  let B := 2^(q-6)
  let Y := 2^q
  let X := 2^s
  let D := Y-1
  have hY : Y=64*B := by
    unfold Y B
    have he : q=6+(q-6) := by omega
    conv => lhs; rw [he,Nat.pow_add,show (2:Nat)^6=64 by decide]
  have hB : 0<B := Nat.two_pow_pos _
  change 42*k+42*r+80<B at hbig
  change (44*X+42*r)%D=(42*k+51)%D at hmod
  have hL : 42*k+51<D := by dsimp [D]; omega
  rw [Nat.mod_eq_of_lt hL] at hmod
  let v := (44*X+42*r)/D
  have he : 44*X+42*r=42*k+51+D*v := by
    have hh := Nat.mod_add_div (44*X+42*r) D
    rw [hmod] at hh
    exact hh.symm
  have hX : 2*X≤Y := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show s+1≤q by omega)
    rw [Nat.pow_succ,Nat.mul_comm] at hh
    exact hh
  have hv : v<23 := by
    by_cases hn : v<23
    · exact hn
    exfalso
    have hv' : 23≤v := by omega
    have hh := Nat.mul_le_mul_left D hv'
    rw [Nat.mul_comm D 23] at hh
    have hD : D+1=Y := by dsimp [D]; omega
    omega
  have hvpos : 0<v := by
    by_cases hn : 0<v
    · exact hn
    exfalso
    have hv0 : v=0 := Nat.eq_zero_of_not_pos hn
    rw [hv0,Nat.mul_zero,Nat.add_zero] at he
    omega
  have hD : D+1=Y := by dsimp [D]; omega
  have he' : 44*X+42*r+v=42*k+51+Y*v := by
    have h := congrArg (fun x : Nat => x*v) hD
    rw [Nat.add_mul,Nat.one_mul] at h
    omega
  have hsb : q-6≤s := by
    by_cases hn : q-6≤s
    · exact hn
    exfalso
    have hx : X≤B := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have hh := Nat.mul_le_mul_left D (show 1≤v by omega)
    rw [Nat.mul_one] at hh
    omega
  have hBX : B∣X := by unfold B X; exact Nat.pow_dvd_pow 2 hsb
  have hBY : B∣Y := by unfold B Y; exact Nat.pow_dvd_pow 2 (by omega)
  have h1 : (44*X)%B=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hBX 44)
  have h2 : (Y*v)%B=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hBY v)
  have hh := congrArg (fun x : Nat => x%B) he'
  have heq : 42*r+v=42*k+51 := by
    rw [show 44*X+42*r+v=44*X+(42*r+v) by omega,
      Nat.add_mod (44*X) (42*r+v),h1,Nat.zero_add,Nat.mod_mod,
      Nat.add_mod (42*k+51) (Y*v),h2,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 42*r+v<B),
      Nat.mod_eq_of_lt (by omega : 42*k+51<B)] at hh
    exact hh
  have hv9 : v=9 := by omega
  have hmain : 44*X=Y*v := by omega
  have hcop : Nat.Coprime 3 2 := by decide
  have hd : 3∣44*X := by rw [hmain,hv9]; exact ⟨3*Y,by omega⟩
  have hx : 3∣X := (show Nat.Coprime 3 44 by decide).dvd_of_dvd_mul_left hd
  have hcop' : Nat.Coprime 3 X := hcop.pow_right s
  have h := Nat.gcd_eq_left hx
  unfold Nat.Coprime at hcop'
  omega

/-- The single trailing High makes the inverse denominator a Mersenne
number. For an authentic leading label (phase one, h=m), the Far length
is logarithmic in k, not linear. -/
theorem one_tail_log_bound {k A T e r : Nat}
    (ht : Target k T) (hs : SourceHFHM A 1 T e (M k) r 1) :
    2^(2*r+1)≤64*(42*k+42*r+80) := by
  obtain ⟨u,z,U,hu,hz,hU,hT,he,huEq,hzEq,hAEq⟩ :=
    u_unique (hfh_source_iff.mpr hs)
  have htarget : 7*U+42*k+44=16*P k := by
    unfold Target BB6.Agent2F321Monotone.L BB6.Agent2F321Monotone.M at ht
    unfold P M
    omega
  let q := 2*r+1
  let D := 2^q-1
  have hd : denom r 1=D := by
    unfold denom D q
    rw [Nat.pow_add,Nat.pow_mul,show (2:Nat)^2=4 by decide,show (2:Nat)^1=2 by decide]
    have hp : 1≤4^r := Nat.pow_pos (by decide)
    omega
  unfold numerator at he
  rw [hd,show (2:Nat)^1-1=1 by decide,Nat.one_mul] at he
  have he0 : D*u+1=U+P k*4+6*r := by change D*u+1=U+(P k*4+6*r) at he; omega
  have h := congrArg (fun x : Nat => 7*x) he0
  simp only [Nat.mul_add,Nat.mul_one] at h
  have hh : 7*(D*u)+42*k+51=44*P k+42*r := by
    rw [show 7*(P k*4)=28*P k by
      calc
        7*(P k*4)=7*4*P k := by rw [Nat.mul_comm (P k) 4,←Nat.mul_assoc]
        _=28*P k := rfl] at h
    omega
  have hmod : (44*P k+42*r)%D=(42*k+51)%D := by
    have hh0 : (7*(D*u))%D=0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact ⟨7*u,by rw [←Nat.mul_assoc,Nat.mul_comm 7 D,Nat.mul_assoc]⟩
    rw [←hh,Nat.add_assoc,Nat.add_mod (7*(D*u)),hh0,Nat.zero_add,Nat.mod_mod]
  have hr : 0<r := hs.2.2.1
  have hq : 3≤q := by dsimp [q]; omega
  let s := M k%q
  have hmod' : (44*2^s+42*r)%D=(42*k+51)%D := by
    have hp := mersenne_power (m:=M k) (q:=q) (by omega)
    change P k%D=2^s%D at hp
    rw [Nat.add_mod (44*P k),Nat.mul_mod 44 (P k),hp,←Nat.mul_mod,←Nat.add_mod] at hmod
    exact hmod
  by_cases hn : 2^q≤64*(42*k+42*r+80)
  · exact hn
  exfalso
  have hq6 : 6≤q := by
    by_cases hn' : 6≤q
    · exact hn'
    exfalso
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show q≤6 by omega)
    change 2^q≤64 at hh
    omega
  have hY : 2^q=64*2^(q-6) := by
    have he : q=6+(q-6) := by omega
    conv => lhs; rw [he,Nat.pow_add,show (2:Nat)^6=64 by decide]
  have hbig : 42*k+42*r+80<2^(q-6) := by omega
  exact bounded_mod_contradiction hq6 (Nat.mod_lt _ (by omega)) hbig hmod'

#print axioms one_tail_log_bound

/-- A simple explicit logarithmic form, useful for enumeration. -/
theorem one_tail_log_exp {k A T e r j : Nat}
    (ht : Target k T) (hs : SourceHFHM A 1 T e (M k) r 1)
    (hj : k+1≤2^j) : 2*r+1≤16+j := by
  have hb := one_tail_log_bound ht hs
  obtain ⟨a0,d0,a1,d1,a,d,hH,hF,hB,hl,hh',hT',hp'⟩ := hs.2.2.2.2.2
  obtain ⟨_,hr,_,_⟩ :=
    source_alternating_budget ht hs.1 hs.2.2.1 (by decide : 0<1)
      hH hF hB hT' hl hh' hj
  unfold M at hr
  have hlin : 64*(42*k+42*r+80)≤65536*(k+1) := by omega
  have hbig := Nat.le_trans hb (Nat.le_trans hlin (Nat.mul_le_mul_left 65536 hj))
  have hpow : 65536*2^j=2^(16+j) := by rw [Nat.pow_add]
  rw [hpow] at hbig
  by_cases he : 2*r+1≤16+j
  · exact he
  exfalso
  have hh := Nat.pow_le_pow_right (by decide : 0<2) (show 16+j+1≤2*r+1 by omega)
  rw [Nat.pow_succ] at hh
  have hp := Nat.two_pow_pos (16+j)
  omega

#print axioms one_tail_log_exp
end BB6.Agent2F321AlternatingBudget
