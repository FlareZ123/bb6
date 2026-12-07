import Lean
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 150000
namespace BB6.Agent2F321AlternatingBudget

/- Generalization of Agent31's one-Far folding proof (Folding.lean)
to every positive Far-block length. -/

theorem dual_fold_pow_dvd (T Q : Int) (j : Nat) :
    Q*T+1 ∣ (Q*T)^j-(-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨Q*T*v+(-1)^j,?_⟩
    rw [Int.pow_succ,Int.pow_succ]
    have hh : (Q*T)^j=(Q*T+1)*v+(-1)^j := by omega
    rw [hh]
    grind

theorem dual_fold_dvd {T Q H U L : Int} {j : Nat}
    (h : Q*T+1 ∣ H*T^j*U+L) :
    Q*T+1 ∣ (-1)^j*H*U+Q^j*L := by
  have hp := dual_fold_pow_dvd T Q j
  have h1 := Int.dvd_mul_of_dvd_right (b:=Q^j) h
  have h2 := Int.dvd_mul_of_dvd_left (c:=H*U) hp
  have h3 := Int.dvd_sub h1 h2
  have he : Q^j*(H*T^j*U+L)-((Q*T)^j-(-1)^j)*(H*U) =
      (-1)^j*H*U+Q^j*L := by
    rw [Int.mul_pow]
    grind
  rwa [he] at h3

private theorem signs (j : Nat) : (-1:Int)^j=1 ∨ (-1:Int)^j=-1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Int.pow_succ]; rcases ih with h|h <;> rw [h] <;> decide

private theorem two_mod3 (n : Nat) : 2^n%3=1∨2^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide

/-- A folded remainder is nonzero modulo three, independently of
the folding parity or number of Far letters. -/
theorem dual_fold_bound {T Q H U L j : Nat}
    (hH : H*U%3≠0) (hL : L%3=0)
    (h : (Q*T+1) ∣ H*T^j*U+L) :
    Q*T+1≤H*U+Q^j*L := by
  have hd : ((Q:Int)*(T:Int)+1) ∣ (H:Int)*(T:Int)^j*(U:Int)+(L:Int) := by
    have hi := Int.ofNat_dvd.mpr h
    simpa using hi
  have hf := dual_fold_dvd hd
  have hm : (Q^j*L)%3=0 := by rw [Nat.mul_mod,hL,Nat.mul_zero,Nat.zero_mod]
  have hc : ((Q^j*L:Nat):Int)=(Q:Int)^j*(L:Int) := by simp
  have hhu : ((H*U:Nat):Int)=(H:Int)*(U:Int) := by simp
  rcases signs j with hs|hs
  · rw [hs,Int.one_mul,←hc,←hhu] at hf
    have hp : 0<((H*U:Nat):Int)+((Q^j*L:Nat):Int) := by omega
    have hh := Int.le_of_dvd hp hf
    omega
  · rw [hs,Int.neg_mul,Int.one_mul,Int.neg_mul,←hc,←hhu] at hf
    have hn : ((Q^j*L:Nat):Int)≠((H*U:Nat):Int) := by omega
    by_cases hl : ((H*U:Nat):Int)<((Q^j*L:Nat):Int)
    · have hp : 0< -((H*U:Nat):Int)+((Q^j*L:Nat):Int) := by omega
      have hh := Int.le_of_dvd hp hf
      omega
    · have hp : 0< -(-((H*U:Nat):Int)+((Q^j*L:Nat):Int)) := by omega
      have hh := Int.le_of_dvd hp (Int.dvd_neg.mpr hf)
      omega

private theorem H_times_two_nonzero {H : Nat} (hH : H%3≠0) (s : Nat) :
    (H*2^s)%3≠0 := by
  have hH' : H%3=1∨H%3=2 := by have := Nat.mod_lt H (by decide : 0<3); omega
  rw [Nat.mul_mod]
  rcases hH' with h|h <;> rcases two_mod3 s with hs|hs <;> rw [h,hs] <;> decide

/-- Uniform two-sided signed fold. Q may be exponentially large in r,
but the argument never loops over Q possible residues. -/
theorem dual_folded_trailing_bound {m b Q H L : Nat}
    (hb : 0<b) (hQ : 0<Q) (hHle : H≤60*Q) (hH : H%3≠0) (hL : L%3=0)
    (h : (Q*2^b+1) ∣ H*2^m+L) :
    2^b≤60+32*Q^(m/b)*L := by
  let T := 2^b
  let j := m/b
  let s := m%b
  have hjs : m=b*j+s := (Nat.div_add_mod m b).symm
  have hsj : s<b := Nat.mod_lt _ hb
  have hpow : 2^m=T^j*2^s := by rw [hjs,Nat.pow_add,Nat.pow_mul]
  have h1 : (Q*T+1) ∣ H*T^j*2^s+L := by rw [hpow,←Nat.mul_assoc] at h; exact h
  by_cases hs : s+6≤b
  · have hh := dual_fold_bound (H_times_two_nonzero hH s) hL h1
    have hp : 64*2^s≤T := by
      have hx := Nat.pow_le_pow_right (by decide : 0<2) hs
      rw [Nat.pow_add,show (2:Nat)^6=64 by decide,Nat.mul_comm] at hx
      exact hx
    have hprod := Nat.mul_le_mul_right (64*2^s) hHle
    rw [show H*(64*2^s)=64*(H*2^s) by ac_rfl] at hprod
    have hprod' := Nat.mul_le_mul_left (60*Q) hp
    rw [show 60*Q*T=60*(Q*T) by ac_rfl] at hprod'
    have hlow : 64*(H*2^s)≤60*(Q*T) := Nat.le_trans hprod hprod'
    have hT : Q*T≤16*(Q^j*L) := by omega
    have hT' := Nat.mul_le_mul_right T (show 1≤Q by omega)
    rw [Nat.one_mul] at hT'
    change T≤60+32*Q^j*L
    rw [Nat.mul_assoc]
    omega
  · let delta := b-s
    have hdelta : delta≤5 := by dsimp [delta]; omega
    have hsum : m+delta=b*(j+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      dsimp [delta]
      omega
    have hpow' : 2^m*2^delta=T^(j+1) := by rw [←Nat.pow_add,hsum,Nat.pow_mul]
    have h2 : (Q*T+1) ∣ H*T^(j+1)*1+2^delta*L := by
      obtain ⟨v,hv⟩ := h
      have hh : (Q*T+1) ∣ (H*2^m+L)*2^delta := by
        refine ⟨v*2^delta,?_⟩
        rw [hv,Nat.mul_assoc]
      rw [Nat.add_mul,Nat.mul_assoc,hpow',Nat.mul_comm L] at hh
      simpa using hh
    have hL' : (2^delta*L)%3=0 := by rw [Nat.mul_mod,hL,Nat.mul_zero,Nat.zero_mod]
    have hH' : H*1%3≠0 := by simpa using hH
    have hup := dual_fold_bound hH' hL' h2
    rw [Nat.mul_one] at hup
    have hp : 2^delta≤32 := Nat.pow_le_pow_right (by decide) hdelta
    have hprod := Nat.mul_le_mul_left (Q^(j+1)) (Nat.mul_le_mul_right L hp)
    rw [Nat.pow_succ] at hprod hup
    rw [show Q^j*Q*(32*L)=Q*(32*(Q^j*L)) by ac_rfl] at hprod
    have hQbound : Q*T≤Q*(60+32*(Q^j*L)) := by
      rw [Nat.mul_add,Nat.mul_comm Q 60]
      omega
    have hT := Nat.le_of_mul_le_mul_left hQbound hQ
    simpa [Nat.mul_assoc] using hT

#print axioms dual_fold_pow_dvd
#print axioms dual_fold_dvd
#print axioms dual_fold_bound
#print axioms dual_folded_trailing_bound
end BB6.Agent2F321AlternatingBudget
