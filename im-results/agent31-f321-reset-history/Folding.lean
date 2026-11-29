import OneFarTailFeeder
import Lean.Elab.Tactic.Omega

namespace BB6.Agent31F321ResetHistory

/-- Polynomial folding modulo the one-Far denominator. -/
theorem fold_pow_dvd (T : Int) (j : Nat) : 3*T+1 ∣ (3*T)^j-(-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨3*T*v+(-1)^j,?_⟩
    rw [Int.pow_succ,Int.pow_succ]
    have hh : (3*T)^j = (3*T+1)*v+(-1)^j := by omega
    rw [hh]
    grind

/-- If a denominator divides an exponential-linear expression, it also
    divides its folded signed remainder for any quotient j. -/
theorem fold_dvd {T Q U L : Int} {j : Nat}
    (h : 3*T+1 ∣ Q*T^j*U+L) :
    3*T+1 ∣ (-1)^j*Q*U+3^j*L := by
  have hp := fold_pow_dvd T j
  have h1 := Int.dvd_mul_of_dvd_right (b:=3^j) h
  have h2 := Int.dvd_mul_of_dvd_left (c:=Q*U) hp
  have h3 := Int.dvd_sub h1 h2
  have he : 3^j*(Q*T^j*U+L)-((3*T)^j-(-1)^j)*(Q*U) = (-1)^j*Q*U+3^j*L := by
    rw [Int.mul_pow]
    grind
  rwa [he] at h3

private theorem sign_cases (j : Nat) : (-1:Int)^j=1 ∨ (-1:Int)^j=-1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Int.pow_succ]; rcases ih with h | h <;> rw [h] <;> decide

private theorem three_pow_mul_mod (j L : Nat) (hj : 0<j) : (3^j*L)%3=0 := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1≤j by omega)
  rw [hv,Nat.pow_add,Nat.pow_one,Nat.mul_assoc,Nat.mul_mod_right]

/-- A nonzero folded signed remainder must have magnitude at least the
    positive denominator. Q is not divisible by 3, and U is a power of 2. -/
theorem fold_bound {T Q U L : Nat} {j : Nat}
    (hj : 0<j) (hQ : Q=64∨Q=92) (hU : U%3=1∨U%3=2)
    (h : (3*T+1) ∣ Q*T^j*U+L) : 3*T+1≤Q*U+3^j*L := by
  have hd : (3*(T:Int)+1) ∣ (Q:Int)*(T:Int)^j*(U:Int)+(L:Int) := by
    have hi := Int.ofNat_dvd.mpr h
    simpa using hi
  have hf := fold_dvd hd
  have hm := three_pow_mul_mod j L hj
  have hQmul : Q*U%3≠0 := by
    rcases hQ with rfl | rfl <;> rcases hU with hU | hU <;> omega
  have hcast : ((3^j*L:Nat):Int) = (3:Int)^j*(L:Int) := by simp
  have hcastQ : ((Q*U:Nat):Int)=(Q:Int)*(U:Int) := by simp only [Int.natCast_mul]
  rcases sign_cases j with hs | hs
  · rw [hs,Int.one_mul,←hcast,←hcastQ] at hf
    have hp : 0<((Q*U:Nat):Int)+((3^j*L:Nat):Int) := by omega
    have hh := Int.le_of_dvd hp hf
    omega
  · rw [hs,Int.neg_mul,Int.one_mul,Int.neg_mul,←hcast,←hcastQ] at hf
    have hn : ((3^j*L:Nat):Int)≠((Q*U:Nat):Int) := by omega
    by_cases hl : ((Q*U:Nat):Int)<((3^j*L:Nat):Int)
    · have hp : 0< -((Q*U:Nat):Int)+((3^j*L:Nat):Int) := by omega
      have hh := Int.le_of_dvd hp hf
      omega
    · have hp : 0< -(-((Q*U:Nat):Int)+((3^j*L:Nat):Int)) := by omega
      have hh := Int.le_of_dvd hp (Int.dvd_neg.mpr hf)
      omega

private theorem two_mod3 (n : Nat) : 2^n%3=1∨2^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide

/-- Uniform folded bound: the trailing High length has sublinear scale
    in the exponent m when L grows polynomially. -/
theorem folded_trailing_bound {m b Q L : Nat} (hb : 0<b) (hbm : b≤m)
    (hQ : Q=64∨Q=92) (h : (3*2^b+1) ∣ Q*2^m+L) :
    2^b≤92+96*3^(m/b)*L := by
  let T := 2^b
  let j := m/b
  let s := m%b
  have hjs : m=b*j+s := (Nat.div_add_mod m b).symm
  have hsj : s<b := Nat.mod_lt _ hb
  have hj : 0<j := by dsimp [j]; exact Nat.div_pos hbm hb
  have hQle : Q≤92 := by omega
  have hpow : 2^m=T^j*2^s := by rw [hjs,Nat.pow_add,Nat.pow_mul]
  have h1 : (3*T+1) ∣ Q*T^j*2^s+L := by rw [hpow,←Nat.mul_assoc] at h; exact h
  by_cases hs : s+6≤b
  · have hdown := fold_bound hj hQ (two_mod3 s) h1
    have hp : 64*2^s≤T := by
      have hh := Nat.pow_le_pow_right (by decide : 0<2) hs
      rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm] at hh
      exact hh
    have hprod := Nat.mul_le_mul_right (2^s) hQle
    have hlow : Q*2^s≤2*T := by omega
    have ht : T≤3^j*L := by omega
    have hh := Nat.mul_le_mul_right (3^j*L) (show 1≤96 by decide)
    simp only [Nat.one_mul,←Nat.mul_assoc] at hh
    change T≤92+96*3^j*L
    omega
  · let delta := b-s
    have hdelta : delta≤5 := by dsimp [delta]; omega
    have hsum : m+delta=b*(j+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      dsimp [delta]
      omega
    have hpow' : 2^m*2^delta=T^(j+1) := by rw [←Nat.pow_add,hsum,Nat.pow_mul]
    have h2 : (3*T+1) ∣ Q*T^(j+1)*1+2^delta*L := by
      obtain ⟨v,hv⟩ := h
      have hh : (3*T+1) ∣ (Q*2^m+L)*2^delta := by
        refine ⟨v*2^delta,?_⟩
        rw [hv,Nat.mul_assoc]
      rw [Nat.add_mul,Nat.mul_assoc,hpow',Nat.mul_comm L] at hh
      simpa using hh
    have hup := fold_bound (j:=j+1) (by omega) hQ (by decide) h2
    have hp : 2^delta≤32 := Nat.pow_le_pow_right (by decide) hdelta
    have hprod := Nat.mul_le_mul_left (3^(j+1)) (Nat.mul_le_mul_right L hp)
    rw [Nat.pow_succ] at hprod hup
    have he : 3^j*3*(32*L)=96*3^j*L := by grind
    rw [he] at hprod
    change T≤92+96*3^j*L
    omega

/-- Root-facing specialization to the exact one-Far feeder equation. -/
theorem feeder_folded_bound {k b z Q : Nat}
    (hb : 0<b) (hbm : b≤scaleExp k) (hQ : Q=64∨Q=92)
    (he : 7*(3*2^b+1)*z=Q*2^scaleExp k+126*k+300+21*b) :
    2^b≤92+96*3^(scaleExp k/b)*(126*k+300+21*b) := by
  apply folded_trailing_bound hb hbm hQ
  refine ⟨7*z,?_⟩
  calc
    Q*2^scaleExp k+(126*k+300+21*b) = 7*(3*2^b+1)*z := by omega
    _ = (3*2^b+1)*(7*z) := by ac_rfl

#print axioms feeder_folded_bound
#print axioms folded_trailing_bound
#print axioms fold_bound
#print axioms fold_pow_dvd
#print axioms fold_dvd
end BB6.Agent31F321ResetHistory
