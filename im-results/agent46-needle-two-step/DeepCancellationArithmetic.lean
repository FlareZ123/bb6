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

/-- Difference-of-even-powers factorization with a positive geometric
cofactor, proved in naturals rather than by cancelling a modular denominator. -/
private theorem even_difference (X h : Nat) (hX : 3≤X) :
    ∃ G : Nat, X^(2*h)=3^(2*h)+(X+3)*(X-3)*G ∧ (0<h → 1≤G) := by
  have hsq : X^2=9+(X+3)*(X-3) := by
    obtain ⟨u,hu⟩ : ∃ u : Nat, X=u+3 := ⟨X-3,by omega⟩
    rw [hu]
    simp only [Nat.add_sub_cancel]
    grind
  induction h with
  | zero => exact ⟨0,by simp,by omega⟩
  | succ h ih =>
    obtain ⟨G,hG,_⟩ := ih
    refine ⟨3^(2*h)+G*X^2,?_,?_⟩
    · have hp : 2*(h+1)=2*h+2 := by omega
      rw [hp,Nat.pow_add X,Nat.pow_add 3,hG]
      have h3 : (3:Nat)^2=9 := by decide
      rw [h3]
      calc
        (3^(2*h)+(X+3)*(X-3)*G)*X^2
            = 3^(2*h)*X^2+(X+3)*(X-3)*G*X^2 := by grind
        _ = 3^(2*h)*9+(X+3)*(X-3)*(3^(2*h)+G*X^2) := by grind
    · intro _
      have hp : 0<3^(2*h) := Nat.pow_pos (by decide)
      omega

private theorem le_three_pow (n : Nat) : n≤3^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp : 0<3^n := Nat.pow_pos (by decide)
    omega

/-- Exact shifted-counter inverse edge in the convention of
TerminalAffineRotation. The odd quotient is explicitly required. -/
def legalParent (b p m : Nat) : Prop :=
  1≤m ∧ ∃ Q : Nat, 3≤Q ∧ Q%2=1 ∧
    2*b+5=(2^m+3)*Q+2*m ∧ p=2^(m-1)*Q

/-- Every nonnegative progression parameter gives a genuine four-edge
inverse chain from a terminal power of two, with unbounded last index.
This is arithmetic; the original-machine correspondence is separate. -/
theorem three_one_actual_chain (z : Nat) :
    let k := 1172+2500*z
    ∃ m b1 b2 b3 b4 : Nat,
      z≤m ∧ 82≤m ∧
      legalParent (2^(k*m-4)) b1 1 ∧ legalParent b1 b2 1 ∧
      legalParent b2 b3 1 ∧ legalParent b3 b4 m ∧
      3^k+859=250*m ∧ (k*m)%100=4 := by
  let k := 1172+2500*z
  obtain ⟨m,he,hm,hkm,hmod⟩ := three_one_progression z
  change 3^k+859=250*m at he
  change (k*m)%100=4 at hkm
  change 2^(k*m)%125=3^k%125 at hmod
  have hml : 82≤m := by omega
  have hzl : z≤m := by
    have hh := le_three_pow k
    have hkz : 250*z≤k := by dsimp [k]; omega
    omega
  have hk2 : 2≤k := by dsimp [k]; omega
  have hkEven : k%2=0 := by dsimp [k]; omega
  have hkm4 : 4≤k*m := by
    have hh := Nat.mul_le_mul hk2 hml
    omega
  let X := 2^m
  let D := X+3
  have hX : 378≤X := by
    have hh : 2^9≤2^m := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [X]
    omega
  have hk : k=2*(k/2) := by omega
  have hp : X^k=2^(k*m) := by
    dsimp [X]
    rw [←Nat.pow_mul,Nat.mul_comm m k]
  obtain ⟨G,hG,hGpos⟩ := even_difference X (k/2) (by omega)
  rw [←hk] at hG
  let W := (X-3)*G
  have hW : X^k=3^k+D*W := by
    dsimp [D,W]
    simpa [Nat.mul_assoc] using hG
  have hD125 : D%125=82 := by
    dsimp [D,X]
    rw [Nat.add_mod,pow_period 2 100 125 m (by decide) (by decide),hm]
    try decide
  have hW125 : W%125=0 := by
    have hh := congrArg (fun n : Nat => n%125) hW
    rw [hp,hmod,Nat.add_mod (3^k) (D*W),Nat.mul_mod D W,hD125] at hh
    omega
  let Q := W/125
  have hQ : W=125*Q := by
    have hh := Nat.div_add_mod W 125
    dsimp [Q]
    omega
  have hQl : 3≤Q := by
    have hg : 1≤G := hGpos (by omega)
    have hh := Nat.mul_le_mul_left (X-3) hg
    dsimp [W] at hQ
    omega
  have hX2 : X%2=0 := by
    dsimp [X]
    obtain ⟨u,hu⟩ : ∃ u : Nat, m=u+1 := ⟨m-1,by omega⟩
    rw [hu,Nat.pow_succ,Nat.mul_mod]
    try simp
  have hpow2 : X^k%2=0 := by
    obtain ⟨u,hu⟩ : ∃ u : Nat, k=u+1 := ⟨k-1,by omega⟩
    rw [hu,Nat.pow_succ,Nat.mul_mod,hX2]
    try simp
  have hpow3 : 3^k%2=1 := by
    rw [pow_period 3 1 2 k (by decide) (by decide),Nat.mod_one]
    try decide
  have hD2 : D%2=1 := by dsimp [D]; omega
  have hQodd : Q%2=1 := by
    have hh := congrArg (fun n : Nat => n%2) hW
    rw [hQ,Nat.add_mod (3^k) (D*(125*Q)),Nat.mul_mod D (125*Q),
      Nat.mul_mod 125 Q,hpow2,hpow3,hD2] at hh
    omega
  have hsum : 2^(k*m)=3^k+D*(125*Q) := by rw [←hp,hW,hQ]
  let T := 2^(k*m-4)
  have htmod : T%125=1 := by
    dsimp [T]
    rw [pow_period 2 100 125 (k*m-4) (by decide) (by decide)]
    have hh : (k*m-4)%100=0 := by omega
    rw [hh]
    try decide
  let q := T/125
  have ht : T=125*q+1 := by
    have hh := Nat.div_add_mod T 125
    dsimp [q]
    omega
  have hq : 1≤q := by
    have hh : 2^8≤T := by
      dsimp [T]
      have he : 8≤k*m-4 := by
        have hh := Nat.mul_le_mul hk2 hml
        omega
      exact Nat.pow_le_pow_right (show (0:Nat)<2 by decide) he
    omega
  have hT16 : 2^(k*m)=16*T := by
    have hh : k*m=4+(k*m-4) := by omega
    calc
      2^(k*m)=2^(4+(k*m-4)) := congrArg (fun n : Nat => 2^n) hh
      _=16*T := by rw [Nat.pow_add] <;> rfl
  let b1 := 50*q+1
  let b2 := 20*q+1
  let b3 := 8*q+1
  let b4 := 2^(m-1)*Q
  refine ⟨m,b1,b2,b3,b4,hzl,hml,?_,?_,?_,?_,he,hkm⟩
  · change legalParent T b1 1
    refine ⟨by decide,b1,?_,?_,?_,?_⟩
    · dsimp [b1]; omega
    · dsimp [b1]; omega
    · change 2*T+5=5*(50*q+1)+2
      omega
    · simp
  · refine ⟨by decide,b2,?_,?_,?_,?_⟩
    · dsimp [b2]; omega
    · dsimp [b2]; omega
    · change 2*(50*q+1)+5=5*(20*q+1)+2
      omega
    · simp
  · refine ⟨by decide,b3,?_,?_,?_,?_⟩
    · dsimp [b3]; omega
    · dsimp [b3]; omega
    · change 2*(20*q+1)+5=5*(8*q+1)+2
      omega
    · simp
  · refine ⟨by omega,Q,hQl,hQodd,?_,rfl⟩
    have hh : 125*(D*Q)+250*m=2000*q+875 := by
      rw [hT16,ht] at hsum
      have ha : D*(125*Q)=125*(D*Q) := by ac_rfl
      rw [ha] at hsum
      omega
    change 2*(8*q+1)+5=D*Q+2*m
    omega

#print axioms three_one_actual_chain

end BB6.Agent46DeepCancellation
