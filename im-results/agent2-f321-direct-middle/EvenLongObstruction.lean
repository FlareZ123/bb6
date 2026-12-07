import LongTailCandidates
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget

private theorem four_mod3' (n : Nat) : 4^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem eight_mod7' (n : Nat) : 8^n%7=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem odd_a' {b : Nat} (hb : 0<b) : (2^b-1)%2=1 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 1≤b by omega)
  rw [hd,Nat.pow_add,show (2:Nat)^1=2 by decide]
  have hp := Nat.two_pow_pos d
  omega

private theorem pow_one_mod7 {a : Nat} (ha : a%7=1) (t : Nat) :
    a^t%7=1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.pow_succ,Nat.mul_mod,ih,ha]

/-- The divisibility condition in the long even-tail region forces
the only possible residue b=4 mod6, hence 2^b-1=1 mod7. -/
theorem even_tail_divisibility_mod6 {k b : Nat} (hb : b%2=0)
    (hd : 2^b-1 ∣ 42*k+44+7*b) : b%6=4 ∧ (2^b-1)%7=1 := by
  have he : b=2*(b/2) := by omega
  have h3 : 2^b%3=1 := by
    conv => lhs; rw [he,Nat.pow_mul,show (2:Nat)^2=4 by decide]
    exact four_mod3' _
  have hp := Nat.two_pow_pos b
  have ha3 : (2^b-1)%3=0 := by omega
  have h3d : 3∣2^b-1 := Nat.dvd_of_mod_eq_zero ha3
  have hL3 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3d hd)
  have hb6 : b%6=4 := by omega
  have h7 : 2^b%7=2 := by
    have he : b=3*(b/3)+1 := by omega
    conv => lhs; rw [he,Nat.pow_add,Nat.pow_mul,show (2:Nat)^3=8 by decide,Nat.mul_mod,eight_mod7']
  exact ⟨hb6,by omega⟩

/-- In a separated even-tail high branch, the power-of-two shift must
be 3 by mod7. The low equation forces v even, contradicting the
three-factor valuation bound on K. -/
theorem even_high_branch_impossible {a K L r q s v : Nat}
    (ha2 : a%2=1) (ha7 : a%7=1) (hK7 : K%7=2)
    (hL7 : L%7=2) (hL2 : L%2=0)
    (hK16 : ¬16∣K) (hs : s<q)
    (he : K*2^s=2^q*v) (hl : a*(42*r+v)=L) : False := by
  obtain ⟨hd0,hd3⟩ := high_branch_delta hs hK16 he
  let d := q-s
  have hp : 2^q=2^s*2^d := by
    rw [←Nat.pow_add]; congr 1 <;> omega
  rw [hp,show 2^s*2^d*v=(2^d*v)*2^s by ac_rfl] at he
  have hK := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) he
  have h7 := congrArg (·%7) hl
  rw [Nat.mul_mod,ha7,Nat.one_mul,Nat.mod_mod,hL7] at h7
  have hv7 : v%7=2 := by omega
  have hh := congrArg (·%7) hK
  rw [hK7,Nat.mul_mod,hv7] at hh
  have hd : d=3 := by
    have hcases : d=1∨d=2∨d=3 := by dsimp [d]; omega
    rcases hcases with h|h|h
    · rw [h] at hh; contradiction
    · rw [h] at hh; contradiction
    · exact h
  have h2 := congrArg (·%2) hl
  rw [Nat.mul_mod,ha2,Nat.one_mul,Nat.mod_mod,hL2] at h2
  have hv2 : v%2=0 := by omega
  have hvd : 2∣v := Nat.dvd_of_mod_eq_zero hv2
  obtain ⟨w,hw⟩ := hvd
  apply hK16
  rw [hK,hd,hw,show (2:Nat)^3=8 by decide,←Nat.mul_assoc]
  exact Nat.dvd_mul_right 16 w

/-- In the low branch the remainder s is odd and not 1, hence
2^s is divisible by 8. This yields an impossible root residue
after applying the anchor balance. -/
theorem even_low_branch_mod8 {a K L r q s t m b : Nat}
    (_ha7 : a%7=1) (hK7 : K%7=2) (hL7 : L%7=2)
    (hq2 : q%2=0) (hm2 : m%2=1) (hm : m=q*t+s)
    (hb : 3≤b) (ha : a+1=2^b) (he : K*2^s+42*r*a=L) :
    (L+42*r)%8=0 := by
  have hqt : (q*t)%2=0 := by rw [Nat.mul_mod,hq2,Nat.zero_mul]
  have hs2 : s%2=1 := by omega
  have hh := congrArg (·%7) he
  rw [Nat.add_mod,Nat.mul_mod K (2^s) 7,hK7,hL7] at hh
  have hzero : (42*r*a)%7=0 := by
    rw [show 42*r*a=7*(6*r*a) by
      calc
        42*r*a=7*6*r*a := rfl
        _=7*(6*r*a) := by ac_rfl]
    exact Nat.mul_mod_right 7 (6*r*a)
  rw [hzero,Nat.add_zero,Nat.mod_mod] at hh
  have hs3 : 3≤s := by
    by_cases h : s=1
    · rw [h] at hh
      contradiction
    · omega
  have hd : 8∣2^s := Nat.pow_dvd_pow 2 hs3
  have hb8 : 8∣2^b := Nat.pow_dvd_pow 2 hb
  have hsum : L+42*r=K*2^s+42*r*2^b := by
    rw [←ha,Nat.mul_add,Nat.mul_one]
    omega
  rw [hsum]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
    (Nat.dvd_mul_left_of_dvd hd K) (Nat.dvd_mul_left_of_dvd hb8 (42*r)))

/-- The whole long region of the even-tail arithmetic problem forces
b=4 mod6 and L+42r=0 mod8, with no exception. -/
theorem even_long_tail_residue {k b r C j : Nat}
    (hb : 2≤b) (hb2 : b%2=0) (hr : 0<r)
    (hbM : b≤24*k+21) (hrM : 2*r≤24*k+23)
    (hC : C=4∨C=5∨C=8) (hj : k+1≤2^j)
    (hbig : tailCut b ((24*k+21)/(b+2*r)) j+
      tailExp b ((24*k+21)/(b+2*r))+2≤b+2*r)
    (hmod : ((16+7*C*(2^b-1))*2^(24*k+21)+42*r*(2^b-1))%
      (2^(b+2*r)-(2^b-1))=(42*k+44+7*b)%(2^(b+2*r)-(2^b-1))) :
    b%6=4 ∧ (42*k+44+7*b+42*r)%8=0 := by
  let m := 24*k+21
  let q := b+2*r
  let a := 2^b-1
  let t := m/q
  let s := m%q
  let K := (16+7*C*a)*a^t
  let L := 42*k+44+7*b
  have hC8 : C≤8 := by omega
  have hd := general_tail_dvd (show 0<b by omega) hr hbM hrM hC8 hj hbig hmod
  obtain ⟨hb6,ha7⟩ := even_tail_divisibility_mod6 hb2 hd
  change a%7=1 at ha7
  have ha2 : a%2=1 := odd_a' (by omega)
  have hK16 : ¬16∣K := leading_not_dvd16 ha2 hC
  have hK7 : K%7=2 := by
    unfold K
    rw [Nat.mul_mod,pow_one_mod7 ha7,Nat.mul_one,Nat.mod_mod,Nat.mul_assoc 7 C]
    omega
  have hL7 : L%7=2 := by dsimp [L]; omega
  have hL2 : L%2=0 := by dsimp [L]; omega
  have hq2 : q%2=0 := by dsimp [q]; omega
  have hm2 : m%2=1 := by dsimp [m]; omega
  have hm : m=q*t+s := by rw [Nat.add_comm (q*t) s]; exact (Nat.mod_add_div m q).symm
  have hq0 : 0<q := by dsimp [q]; omega
  have hs : s<q := Nat.mod_lt m hq0
  have ha : a+1=2^b := by dsimp [a]; have := Nat.two_pow_pos b; omega
  have hsplit := general_tail_split (show 0<b by omega) hr hbM hrM hC8 hj hbig hmod
  change K*2^s+42*r*a=L ∨ ∃ v, K*2^s=2^q*v ∧ a*(42*r+v)=L at hsplit
  refine ⟨hb6,?_⟩
  rcases hsplit with he|⟨v,hv,hl⟩
  · exact even_low_branch_mod8 ha7 hK7 hL7 hq2 hm2 hm (by omega) ha he
  · exact False.elim (even_high_branch_impossible ha2 ha7 hK7 hL7 hL2 hK16 hs hv hl)

#print axioms even_tail_divisibility_mod6
#print axioms even_high_branch_impossible
#print axioms even_low_branch_mod8
#print axioms even_long_tail_residue
end BB6.Agent2F321AlternatingBudget
