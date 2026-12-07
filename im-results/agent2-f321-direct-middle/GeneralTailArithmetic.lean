import SeparatedModulus
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget

def tailExp (b t : Nat) := 6+b*(t+1)
def tailCut (b t j : Nat) := b+max (j+9) (tailExp b t)+1

private theorem monoPow {u v : Nat} (h : u≤v) : 2^u≤2^v :=
  Nat.pow_le_pow_right (by decide : 0<2) h

private theorem largeP (k : Nat) : 210*k+191<2^(24*k+21) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 24*(k+1)+21=24*k+21+24 by omega,Nat.pow_add,
      show (2:Nat)^24=16777216 by decide]
    omega

/-- The arithmetic obstruction for all tail lengths: in the large-q
region, the reduced numerator splits exactly into high and low parts. -/
theorem general_tail_split {k b r C j : Nat}
    (hb : 0<b) (hr : 0<r) (hbM : b≤24*k+21) (hrM : 2*r≤24*k+23)
    (hC : C≤8) (hj : k+1≤2^j)
    (hbig : tailCut b ((24*k+21)/(b+2*r)) j+
      tailExp b ((24*k+21)/(b+2*r))+2≤b+2*r)
    (hmod : ((16+7*C*(2^b-1))*2^(24*k+21)+42*r*(2^b-1))%
      (2^(b+2*r)-(2^b-1))=(42*k+44+7*b)%(2^(b+2*r)-(2^b-1))) :
    let m := 24*k+21
    let q := b+2*r
    let a := 2^b-1
    let t := m/q
    let s := m%q
    let K := (16+7*C*a)*a^t
    let L := 42*k+44+7*b
    (K*2^s+42*r*a=L) ∨ ∃ v, K*2^s=2^q*v ∧ a*(42*r+v)=L := by
  let m := 24*k+21
  let q := b+2*r
  let a := 2^b-1
  let t := m/q
  let s := m%q
  let K := (16+7*C*a)*a^t
  let L := 42*k+44+7*b
  let J := 42*r*a
  let E := tailExp b t
  let d := tailCut b t j
  let B := 2^d
  let D := 2^q-a
  have ha0 : 0<a := by
    have hh := monoPow (show 1≤b by omega)
    change 2≤2^b at hh
    dsimp [a]; omega
  have ha : a<2^b := by dsimp [a]; have := Nat.two_pow_pos b; omega
  have hq : b+2≤q := by dsimp [q]; omega
  have hq0 : 0<q := by omega
  have hDhalf : 2^(q-1)<D := by
    have hpow := monoPow (show b≤q-2 by omega)
    have h1 : 2^q=2^(q-2)*4 := by
      rw [show (4:Nat)=2^2 by decide,←Nat.pow_add]; congr 1 <;> omega
    have h2 : 2^(q-1)=2^(q-2)*2 := by
      rw [←Nat.pow_succ]; congr 1 <;> omega
    have hpos := Nat.two_pow_pos (q-2)
    dsimp [D]; omega
  have hD0 : 0<D := Nat.lt_trans (Nat.two_pow_pos _) hDhalf
  have hY : 2^q=D+a := by
    change 2^q=(2^q-a)+a
    have hh := monoPow (show b≤q by omega)
    omega
  have hs : s<q := Nat.mod_lt _ hq0
  have hX : 2^s≤D := Nat.le_trans (monoPow (by omega)) (by omega : 2^(q-1)≤D)
  have hc : 16+7*C*a<64*2^b := by
    have hh := Nat.mul_le_mul_right (7*a) hC
    rw [show C*(7*a)=7*C*a by ac_rfl,show 8*(7*a)=56*a by omega] at hh
    have hpos := Nat.two_pow_pos b
    omega
  have hK : K<2^E := by
    have hp : a^t≤(2^b)^t := Nat.pow_le_pow_left (by omega) t
    have h := Nat.mul_lt_mul_of_lt_of_le hc hp (Nat.pow_pos (Nat.two_pow_pos b))
    change K<64*2^b*(2^b)^t at h
    rw [←Nat.pow_mul,show (64:Nat)=2^6 by decide,←Nat.pow_add,←Nat.pow_add] at h
    have he : 6+b+b*t=E := by unfold E tailExp; rw [Nat.mul_add,Nat.mul_one]; omega
    rwa [he] at h
  have hR : 42*r<2^(j+9) := by
    have hh := Nat.mul_le_mul_left 512 hj
    rw [show 512*2^j=2^(j+9) by rw [Nat.pow_add]; omega] at hh
    omega
  have hJ : J<2^(b+j+9) := by
    have hh := Nat.mul_lt_mul_of_le_of_lt (show 42*r≤2^(j+9) by omega)
      ha (Nat.two_pow_pos (j+9))
    change J<2^(j+9)*2^b at hh
    rw [←Nat.pow_add,show j+9+b=b+j+9 by omega] at hh
    exact hh
  have hAK : a*K<2^(b+E) := by
    have hh := Nat.mul_lt_mul_of_le_of_lt (show a≤2^b by omega) hK (Nat.two_pow_pos b)
    rwa [←Nat.pow_add] at hh
  have hd1 : b+j+9≤d-1 := by
    have hh := Nat.le_max_left (j+9) E
    unfold d tailCut
    change j+9≤max (j+9) (tailExp b t) at hh
    omega
  have hd2 : b+E≤d-1 := by
    have hh := Nat.le_max_right (j+9) E
    unfold d tailCut
    change tailExp b t≤max (j+9) (tailExp b t) at hh
    omega
  have hd0 : 0<d := by dsimp [d,tailCut]; omega
  have hlow : J+a*K<B := by
    have h1 := Nat.lt_of_lt_of_le hJ (monoPow hd1)
    have h2 := Nat.lt_of_lt_of_le hAK (monoPow hd2)
    have he : B=2^(d-1)*2 := by unfold B; rw [←Nat.pow_succ]; congr 1 <;> omega
    omega
  have hL : L<B := by
    have hh := Nat.mul_le_mul_left 256 hj
    rw [show 256*2^j=2^(j+8) by rw [Nat.pow_add]; omega] at hh
    have hL' : L<2^(j+8) := by dsimp [L]; omega
    exact Nat.lt_of_lt_of_le hL' (monoPow (by omega))
  change d+E+2≤q at hbig
  have hBD : B≤D := Nat.le_trans (monoPow (by omega)) (by omega : 2^(q-1)≤D)
  have hsmall : K*B+J<D := by
    have h1 := Nat.mul_lt_mul_of_pos_right hK (Nat.two_pow_pos d)
    change K*B<2^E*2^d at h1
    rw [←Nat.pow_add] at h1
    have h2 : B≤2^(E+d) := monoPow (by omega)
    have h3 := monoPow (show E+d+1≤q-1 by omega)
    rw [Nat.pow_succ] at h3
    omega
  have hBY : B∣2^q := Nat.pow_dvd_pow 2 (by omega)
  have hcase : 2^s≤B ∨ B∣2^s := by
    rcases Nat.le_total s d with h|h
    · exact Or.inl (monoPow h)
    · exact Or.inr (Nat.pow_dvd_pow 2 h)
  change ((16+7*C*a)*2^m+J)%D=L%D at hmod
  have hp := near_power_reduce (m:=m) hY
  change 2^m%D=(2^s*a^t)%D at hp
  rw [Nat.add_mod ((16+7*C*a)*2^m) J D,
      Nat.mul_mod (16+7*C*a) (2^m) D,hp,←Nat.mul_mod,←Nat.add_mod,
      show (16+7*C*a)*(2^s*a^t)=K*2^s by unfold K; ac_rfl] at hmod
  have hspl := separated_modulus hY hD0 hX hBD (by omega : J<D)
    hsmall hlow hL hBY hcase hmod
  change K*2^s+J=L ∨ ∃ v, K*2^s=2^q*v ∧ a*(42*r+v)=L
  rcases hspl with h|⟨v,h1,h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨v,h1,?_⟩
    rw [Nat.mul_add,Nat.mul_comm a (42*r)]
    exact h2

/-- A large-q exact feeder must have 2^b-1 dividing its linear low part.
This is a nontrivial restriction even when both b and r vary. -/
theorem general_tail_dvd {k b r C j : Nat}
    (hb : 0<b) (hr : 0<r) (hbM : b≤24*k+21) (hrM : 2*r≤24*k+23)
    (hC : C≤8) (hj : k+1≤2^j)
    (hbig : tailCut b ((24*k+21)/(b+2*r)) j+
      tailExp b ((24*k+21)/(b+2*r))+2≤b+2*r)
    (hmod : ((16+7*C*(2^b-1))*2^(24*k+21)+42*r*(2^b-1))%
      (2^(b+2*r)-(2^b-1))=(42*k+44+7*b)%(2^(b+2*r)-(2^b-1))) :
    2^b-1 ∣ 42*k+44+7*b := by
  let m := 24*k+21
  let q := b+2*r
  let a := 2^b-1
  let t := m/q
  let s := m%q
  let K := (16+7*C*a)*a^t
  let L := 42*k+44+7*b
  have ha0 : 0<a := by
    have hh := monoPow (show 1≤b by omega)
    change 2≤2^b at hh
    dsimp [a]; omega
  have hspl := general_tail_split hb hr hbM hrM hC hj hbig hmod
  change K*2^s+42*r*a=L ∨ ∃ v, K*2^s=2^q*v ∧ a*(42*r+v)=L at hspl
  change a∣L
  rcases hspl with h|⟨v,_,hv⟩
  · by_cases ht : 0<t
    · have hd : a∣a^t := by
        have hh := Nat.pow_dvd_pow a (show 1≤t by omega)
        simpa using hh
      have hh := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hd (16+7*C*a)) (2^s)
      rw [←h]
      exact Nat.dvd_add hh (Nat.dvd_mul_left_of_dvd (Nat.dvd_refl a) (42*r))
    · have ht0 : t=0 := Nat.eq_zero_of_not_pos ht
      have hs : s=m := by
        have hh := Nat.mod_add_div m q
        change s+q*t=m at hh
        rw [ht0,Nat.mul_zero,Nat.add_zero] at hh
        exact hh
      have hK : 1≤K := by unfold K; rw [ht0,Nat.pow_zero,Nat.mul_one]; omega
      have h1 := Nat.mul_le_mul_right (2^s) hK
      rw [Nat.one_mul,hs] at h1
      have h2 := largeP k
      change 210*k+191<2^m at h2
      have h3 : L≤210*k+191 := by dsimp [L]; omega
      rw [hs] at h
      exfalso
      omega
  · exact ⟨42*r+v,hv.symm⟩

#print axioms general_tail_split
#print axioms general_tail_dvd
end BB6.Agent2F321AlternatingBudget

namespace BB6.Agent2F321AlternatingBudget

/-- Clear the quotient in the short-q region without losing the two
branches of the maximum. This gives a sublinear Far-length bound when
the trailing High length is fixed. -/
theorem short_tail_quadratic {m b q j : Nat} (hq : 0<q)
    (hs : q<tailCut b (m/q) j+tailExp b (m/q)+2) :
    q*q<2*b*m+(3*b+15)*q ∨ q*q<b*m+(2*b+j+18)*q := by
  let t := m/q
  have ht : q*t≤m := by
    have hh := Nat.mod_add_div m q
    change m%q+q*t=m at hh
    omega
  have he : tailExp b t=6+b*t+b := by unfold tailExp; rw [Nat.mul_add,Nat.mul_one]; omega
  change q<tailCut b t j+tailExp b t+2 at hs
  unfold tailCut at hs
  rw [he] at hs
  by_cases h : j+9≤6+b*t+b
  · rw [Nat.max_eq_right h] at hs
    have h1 : q<2*b*t+(3*b+15) := by rw [Nat.mul_assoc]; omega
    have h2 := Nat.mul_lt_mul_of_pos_right h1 hq
    rw [Nat.add_mul,show 2*b*t*q=2*b*(q*t) by ac_rfl] at h2
    have h3 := Nat.mul_le_mul_left (2*b) ht
    omega
  · rw [Nat.max_eq_left (by omega : 6+b*t+b≤j+9)] at hs
    have h1 : q<b*t+(2*b+j+18) := by omega
    have h2 := Nat.mul_lt_mul_of_pos_right h1 hq
    rw [Nat.add_mul,show b*t*q=b*(q*t) by ac_rfl] at h2
    have h3 := Nat.mul_le_mul_left b ht
    omega

/-- Necessary arithmetic bound: either the tail modulus divides the
linear offset, or the Far length lies in one of two quadratic windows. -/
theorem general_tail_quadratic {k b r C j : Nat}
    (hb : 0<b) (hr : 0<r) (hbM : b≤24*k+21) (hrM : 2*r≤24*k+23)
    (hC : C≤8) (hj : k+1≤2^j)
    (hmod : ((16+7*C*(2^b-1))*2^(24*k+21)+42*r*(2^b-1))%
      (2^(b+2*r)-(2^b-1))=(42*k+44+7*b)%(2^(b+2*r)-(2^b-1))) :
    let q := b+2*r
    let m := 24*k+21
    (2^b-1 ∣ 42*k+44+7*b) ∨
      q*q<2*b*m+(3*b+15)*q ∨ q*q<b*m+(2*b+j+18)*q := by
  let q := b+2*r
  let m := 24*k+21
  change (2^b-1 ∣ 42*k+44+7*b) ∨
      q*q<2*b*m+(3*b+15)*q ∨ q*q<b*m+(2*b+j+18)*q
  by_cases h : tailCut b (m/q) j+tailExp b (m/q)+2≤q
  · exact Or.inl (general_tail_dvd hb hr hbM hrM hC hj h hmod)
  · exact Or.inr (short_tail_quadratic (by dsimp [q]; omega) (by omega))

/-- The two-tail case has no exceptional divisibility branch: 3 does
not divide 42k+58. This proves an all-k sublinear Far length. -/
theorem two_tail_quadratic {k r C j : Nat}
    (hr : 0<r) (hrM : 2*r≤24*k+23) (hC : C≤8) (hj : k+1≤2^j)
    (hmod : ((16+21*C)*2^(24*k+21)+126*r)%(2^(2+2*r)-3)=
      (42*k+58)%(2^(2+2*r)-3)) :
    let q := 2+2*r
    let m := 24*k+21
    q*q<4*m+21*q ∨ q*q<2*m+(j+22)*q := by
  have hm : ((16+7*C*(2^2-1))*2^(24*k+21)+42*r*(2^2-1))%
    (2^(2+2*r)-(2^2-1))=(42*k+44+7*2)%(2^(2+2*r)-(2^2-1)) := by
    simpa [show 7*C*3=21*C by omega,show 42*r*3=126*r by omega,
      show 42*k+44+14=42*k+58 by omega] using hmod
  have hh := general_tail_quadratic (b:=2) (by decide : 0<2) hr (by omega) hrM hC hj hm
  rcases hh with hd|h|h
  · have hd' : 3∣42*k+58 := by
      change 3∣42*k+44+14 at hd
      rwa [show 42*k+44+14=42*k+58 by omega] at hd
    omega
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa [show 2*2+j+18=j+22 by omega] using h)

#print axioms short_tail_quadratic
#print axioms general_tail_quadratic
#print axioms two_tail_quadratic
end BB6.Agent2F321AlternatingBudget
