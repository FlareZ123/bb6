import Lean
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option exponentiation.threshold 3000
namespace BB6.Agent46DeepCancellation

private theorem pow_period (a p M n : Nat) (hM : 1 < M)
    (h : a^p % M = 1) : a^n % M = a^(n%p) % M := by
  have hp (q : Nat) : a^(p*q)%M=1 := by
    induction q with
    | zero => simpa using Nat.mod_eq_of_lt hM
    | succ q ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, h]
      simpa using Nat.mod_eq_of_lt hM
  calc
    a^n%M = a^(p*(n/p)+n%p)%M := congrArg (fun z : Nat => a^z%M) (Nat.div_add_mod n p).symm
    _ = a^(n%p)%M := by rw [Nat.pow_add,Nat.mul_mod,hp]; try simp

private theorem pow_five_zero (s : Nat) (hs : 0<s) : 5^s%5=0 := by
  obtain ⟨i,rfl⟩ : ∃ i : Nat, s=i+1 := ⟨s-1,by omega⟩
  rw [Nat.pow_succ,Nat.mul_mod]
  simp

private theorem pow_two_eight_zero (s : Nat) (hs : 3≤s) : 2^s%8=0 := by
  obtain ⟨i,rfl⟩ : ∃ i : Nat, s=3+i := ⟨s-3,by omega⟩
  rw [Nat.pow_add,Nat.mul_mod]
  simp

/-- Arithmetic necessity for a large cancellation after a run of index-one
inverse steps. The first equation is its exact correction equation; the
second is the necessary reduction of full denominator divisibility modulo 5. -/
theorem repeated_one_necessary (s k m : Nat) (hs : 0<s) (hk : k%2=0)
    (he : 3^k+7*5^s=2*5^s*m+2^(s+1))
    (hm : 2^(k*m)%5=3^k%5) : s%4=3 := by
  have h5 := pow_five_zero s hs
  have hc : 3^k%5=2^(s+1)%5 := by
    have hh := congrArg (fun z : Nat => z%5) he
    change (3^k+7*5^s)%5=(2*5^s*m+2^(s+1))%5 at hh
    have hl : (7*5^s)%5=0 := by rw [Nat.mul_mod,h5]; try simp
    have hr : (2*5^s*m)%5=0 := by
      have h : (2*5^s)%5=0 := by rw [Nat.mul_mod,h5]; try simp
      rw [Nat.mul_mod,h]; try simp
    rw [Nat.add_mod (3^k) (7*5^s),Nat.add_mod (2*5^s*m) (2^(s+1)),hl,hr] at hh
    simpa using hh
  have h3 := pow_period 3 4 5 k (by decide) (by decide)
  have h2 := pow_period 2 4 5 (s+1) (by decide) (by decide)
  have hk4 : k%4=0 ∨ k%4=2 := by omega
  have hsodd : s%2=1 := by
    have hc' : 3^(k%4)%5=2^((s+1)%4)%5 := h3.symm.trans (hc.trans h2)
    have hcases : (s+1)%4=0 ∨ (s+1)%4=1 ∨ (s+1)%4=2 ∨ (s+1)%4=3 := by omega
    rcases hk4 with h|h <;> rcases hcases with h'|h'|h'|h' <;>
      simp [h,h'] at hc' <;> omega
  by_cases hsmall : s=1
  · subst s
    have h3v : 3^k%5=4 := by simpa using hc
    have hkr : k%4=2 := by
      rcases hk4 with h|h
      · simp [h] at h3
        omega
      · exact h
    have h40 : 3^k%40=9 := by
      rw [pow_period 3 4 40 k (by decide) (by decide),hkr]
      try decide
    have he' : 3^k+31=10*m := by simp at he; omega
    have hmr : m%4=0 := by omega
    have hkm : (k*m)%4=0 := by rw [Nat.mul_mod,hmr]; try simp
    have h2v : 2^(k*m)%5=1 := by
      rw [pow_period 2 4 5 (k*m) (by decide) (by decide),hkm]
      try decide
    omega
  · have hs3 : 3≤s := by omega
    have h58 : 5^s%8=5 := by
      rw [pow_period 5 2 8 s (by decide) (by decide),hsodd]
      try decide
    have h38 : 3^k%8=1 := by
      rw [pow_period 3 2 8 k (by decide) (by decide),hk]
      try decide
    have h28 := pow_two_eight_zero (s+1) (by omega)
    have hleft : (3^k+7*5^s)%8=4 := by
      rw [Nat.add_mod,Nat.mul_mod 7 (5^s),h58,h38]
      try decide
    have hright : (2*5^s*m+2^(s+1))%8=(2*m)%8 := by
      rw [Nat.add_mod,h28]
      simp only [Nat.add_zero,Nat.mod_mod]
      rw [Nat.mul_mod (2*5^s) m,Nat.mul_mod 2 (5^s),h58]
      simp only [show (2:Nat)%8=2 by decide,show (2*5:Nat)%8=2 by decide]
      exact (Nat.mul_mod 2 m 8).symm
    have hmr : m%4=2 := by
      have hh := hleft.symm.trans ((congrArg (fun z : Nat => z%8) he).trans hright)
      omega
    have hkm : (k*m)%4=0 := by
      rw [Nat.mul_mod,hmr]
      rcases hk4 with h|h <;> rw [h] <;> decide
    have h2v : 2^(k*m)%5=1 := by
      rw [pow_period 2 4 5 (k*m) (by decide) (by decide),hkm]
      try decide
    have hval : 2^((s+1)%4)%5=1 := h2.symm.trans (hc.symm.trans (hm.symm.trans h2v))
    have hcases : (s+1)%4=0 ∨ (s+1)%4=1 ∨ (s+1)%4=2 ∨ (s+1)%4=3 := by omega
    rcases hcases with h|h|h|h <;> simp [h] at hval <;> omega

/-- A concrete infinite arithmetic progression of exact cancellation
parameters for three consecutive index-one steps. -/
theorem three_one_progression (z : Nat) :
    let k := 1172+2500*z
    ∃ m : Nat, 3^k+859=250*m ∧ m%100=82 ∧
      (k*m)%100=4 ∧ 2^(k*m)%125=3^k%125 := by
  let k := 1172+2500*z
  have hk : k%2500=1172 := by dsimp [k]; omega
  have hr : 3^k%25000=19641 := by
    rw [pow_period 3 2500 25000 k (by decide) (by decide),hk]
    try decide
  let q := 3^k/25000
  let m := 100*q+82
  have he : 3^k+859=250*m := by
    have hh := Nat.div_add_mod (3^k) 25000
    dsimp [m,q]
    omega
  have hm : m%100=82 := by dsimp [m]; omega
  have hkr : k%100=72 := by dsimp [k]; omega
  have hkm : (k*m)%100=4 := by rw [Nat.mul_mod,hkr,hm]; try decide
  have hp : 2^(k*m)%125=16 := by
    rw [pow_period 2 100 125 (k*m) (by decide) (by decide),hkm]
    try decide
  have hq : 3^k%125=16 := by omega
  exact ⟨m,he,hm,hkm,hp.trans hq.symm⟩

#print axioms repeated_one_necessary
#print axioms three_one_progression
end BB6.Agent46DeepCancellation
