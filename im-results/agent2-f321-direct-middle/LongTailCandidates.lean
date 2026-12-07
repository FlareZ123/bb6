import GeneralTailArithmetic
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget

private theorem monoPow' {u v : Nat} (h : u≤v) : 2^u≤2^v :=
  Nat.pow_le_pow_right (by decide : 0<2) h

private theorem exp_lt_of_pow_lt {u v : Nat} (h : 2^u<2^v) : u<v := by
  by_cases hn : u<v
  · exact hn
  exfalso
  have hh := monoPow' (show v≤u by omega)
  omega

private theorem largeP' (k : Nat) : 210*k+191<2^(24*k+21) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 24*(k+1)+21=24*k+21+24 by omega,Nat.pow_add,
      show (2:Nat)^24=16777216 by decide]
    omega

private theorem odd_a (b : Nat) (hb : 0<b) : (2^b-1)%2=1 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  rw [hd,Nat.pow_add,show (2:Nat)^1=2 by decide]
  have hp := Nat.two_pow_pos d
  omega

private theorem odd_pow' {a : Nat} (ha : a%2=1) (t : Nat) : a^t%2=1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.pow_succ,Nat.mul_mod,ih,ha]

/-- The coefficient of the high branch has at most three factors of
two for every allowed leading label. No variable-exponent valuation
oracle is used. -/
theorem leading_not_dvd16 {a C t : Nat} (ha : a%2=1) (hC : C=4∨C=5∨C=8) :
    ¬16∣(16+7*C*a)*a^t := by
  have hp := odd_pow' ha t
  rcases hC with rfl|rfl|rfl
  · intro hd
    have hh : 8∣(16+7*4*a)*a^t := Nat.dvd_trans (by decide : 8∣16) hd
    have he : (16+7*4*a)*a^t=4*((4+7*a)*a^t) := by
      rw [show 16+7*4*a=4*(4+7*a) by omega,Nat.mul_assoc]
    rw [he] at hh
    change 4*2∣4*((4+7*a)*a^t) at hh
    have hh' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) hh
    have hz := Nat.mod_eq_zero_of_dvd hh'
    rw [Nat.mul_mod,hp] at hz
    omega
  · intro hd
    have hh : 2∣(16+7*5*a)*a^t := Nat.dvd_trans (by decide : 2∣16) hd
    have hz := Nat.mod_eq_zero_of_dvd hh
    rw [Nat.mul_mod,hp] at hz
    omega
  · intro hd
    have he : (16+7*8*a)*a^t=8*((2+7*a)*a^t) := by
      rw [show 16+7*8*a=8*(2+7*a) by omega,Nat.mul_assoc]
    rw [he] at hd
    change 8*2∣8*((2+7*a)*a^t) at hd
    have hh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8) hd
    have hz := Nat.mod_eq_zero_of_dvd hh
    rw [Nat.mul_mod,hp] at hz
    omega

/-- In a separated high branch the remainder is within three of the
end of its q-bit block. -/
theorem high_branch_delta {K q s v : Nat} (hs : s<q) (hK : ¬16∣K)
    (he : K*2^s=2^q*v) : 0<q-s ∧ q-s≤3 := by
  have hpow : 2^q=2^s*2^(q-s) := by
    rw [←Nat.pow_add]; congr 1 <;> omega
  rw [hpow,show 2^s*2^(q-s)*v=(2^(q-s)*v)*2^s by ac_rfl] at he
  have hk := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) he
  constructor
  · omega
  · by_cases hn : q-s≤3
    · exact hn
    exfalso
    have hd : 16∣2^(q-s) := by
      change 2^4∣2^(q-s)
      exact Nat.pow_dvd_pow 2 (by omega)
    apply hK
    rw [hk]
    exact Nat.dvd_mul_right_of_dvd hd v

/-- Exact split narrows every long q to a quotient of a near-neighbor
of m. The low branch has logarithmic t,s; the high branch has
logarithmic t and a shift delta≤3. These bounds require b≥2, while
the separate Mersenne theorem covers authentic b=1. -/
theorem long_tail_candidates {k b r C j : Nat}
    (hb : 2≤b) (hr : 0<r) (hbM : b≤24*k+21) (hrM : 2*r≤24*k+23)
    (hC : C=4∨C=5∨C=8) (hj : k+1≤2^j)
    (hbig : tailCut b ((24*k+21)/(b+2*r)) j+
      tailExp b ((24*k+21)/(b+2*r))+2≤b+2*r)
    (hmod : ((16+7*C*(2^b-1))*2^(24*k+21)+42*r*(2^b-1))%
      (2^(b+2*r)-(2^b-1))=(42*k+44+7*b)%(2^(b+2*r)-(2^b-1))) :
    let m := 24*k+21
    let q := b+2*r
    b≤j+8 ∧
      ((∃ t s, 0<t ∧ t<j+8 ∧ s<j+8 ∧ m=q*t+s) ∨
       (∃ t δ, t<j+11 ∧ 0<δ ∧ δ≤3 ∧ m+δ=q*(t+1))) := by
  let m := 24*k+21
  let q := b+2*r
  let a := 2^b-1
  let t := m/q
  let s := m%q
  let K := (16+7*C*a)*a^t
  let L := 42*k+44+7*b
  have hC8 : C≤8 := by omega
  have hd := general_tail_dvd (show 0<b by omega) hr hbM hrM hC8 hj hbig hmod
  change a∣L at hd
  have hL : L<2^(j+8) := by
    have hh := Nat.mul_le_mul_left 256 hj
    rw [show 256*2^j=2^(j+8) by rw [Nat.pow_add]; omega] at hh
    dsimp [L]; omega
  have hL0 : 0<L := by dsimp [L]; omega
  have ha : a≤L := Nat.le_of_dvd hL0 hd
  have hb' : b≤j+8 := by
    have hp := Nat.two_pow_pos b
    have hh : 2^b≤2^(j+8) := by dsimp [a] at ha; omega
    by_cases hn : b≤j+8
    · exact hn
    exfalso
    have h := monoPow' (show j+8+1≤b by omega)
    rw [Nat.pow_succ] at h
    have hpos := Nat.two_pow_pos (j+8)
    omega
  have ha2 : 2≤a := by
    have hp := monoPow' (show 2≤b by omega)
    change 4≤2^b at hp
    dsimp [a]; omega
  have haT : 2^t≤a^t := Nat.pow_le_pow_left ha2 t
  have hK : 1≤K := by
    have hp := Nat.pow_pos (show 0<a by omega) (n:=t)
    have hh := Nat.mul_le_mul_right (a^t) (show 1≤16+7*C*a by omega)
    dsimp [K]
    omega
  have hK' : a^t≤K := by
    have hh := Nat.mul_le_mul_right (a^t) (show 1≤16+7*C*a by omega)
    change 1*a^t≤K at hh
    simpa using hh
  have hq : 0<q := by dsimp [q]; omega
  have hs : s<q := Nat.mod_lt m hq
  have hm : s+q*t=m := Nat.mod_add_div m q
  have hsplit := general_tail_split (show 0<b by omega) hr hbM hrM hC8 hj hbig hmod
  change K*2^s+42*r*a=L ∨ ∃ v, K*2^s=2^q*v ∧ a*(42*r+v)=L at hsplit
  refine ⟨hb',?_⟩
  rcases hsplit with he|⟨v,hv,hl⟩
  · left
    have hsmall : K*2^s≤L := by omega
    have h1 := Nat.mul_le_mul_right (2^s) hK
    rw [Nat.one_mul] at h1
    have hs' : s<j+8 := exp_lt_of_pow_lt (Nat.lt_of_le_of_lt (Nat.le_trans h1 hsmall) hL)
    have h2 := Nat.mul_le_mul_left K (show 1≤2^s by exact Nat.two_pow_pos s)
    rw [Nat.mul_one] at h2
    have ht' : t<j+8 := exp_lt_of_pow_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans haT (Nat.le_trans hK' (Nat.le_trans h2 hsmall))) hL)
    have ht0 : 0<t := by
      by_cases ht : t=0
      · exfalso
        rw [ht,Nat.mul_zero,Nat.add_zero] at hm
        have hlarge : 210*k+191<2^m := largeP' k
        have hl' : L≤210*k+191 := by dsimp [L]; omega
        rw [hm] at h1 hsmall
        omega
      · exact Nat.pos_of_ne_zero ht
    exact ⟨t,s,ht0,ht',hs',by change m=q*t+s; rw [Nat.add_comm (q*t) s]; exact hm.symm⟩
  · right
    have hodd : a%2=1 := odd_a b (by omega)
    have hK16 : ¬16∣K := leading_not_dvd16 hodd hC
    obtain ⟨hδ,hδ3⟩ := high_branch_delta hs hK16 hv
    let δ := q-s
    have hpow : 2^q=2^s*2^δ := by
      rw [←Nat.pow_add]; congr 1 <;> omega
    rw [hpow,show 2^s*2^δ*v=(2^δ*v)*2^s by ac_rfl] at hv
    have he := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) hv
    have hvle : v≤L := by
      have hh := Nat.mul_le_mul_right (42*r+v) (show 1≤a by omega)
      rw [Nat.one_mul,hl] at hh
      omega
    have h8 : 2^δ≤8 := monoPow' hδ3
    have h1 := Nat.mul_le_mul h8 hvle
    rw [←he] at h1
    have h2 : K<2^(j+11) := by
      have hp := Nat.mul_lt_mul_of_pos_left hL (by decide : 0<8)
      rw [show 8*2^(j+8)=2^(j+11) by
        rw [show (8:Nat)=2^3 by decide,←Nat.pow_add]; congr 1 <;> omega] at hp
      omega
    have ht' : t<j+11 := exp_lt_of_pow_lt
      (Nat.lt_of_le_of_lt (Nat.le_trans haT hK') h2)
    refine ⟨t,δ,ht',hδ,hδ3,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    change m+(q-s)=q*t+q
    omega

#print axioms leading_not_dvd16
#print axioms high_branch_delta
#print axioms long_tail_candidates
end BB6.Agent2F321AlternatingBudget
