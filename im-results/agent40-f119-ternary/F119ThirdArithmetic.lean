import Std

namespace F119ThirdArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000

def coeff (i : Fin 4) : Nat := #[681,687,627,741][i.val]!
def class60 (i : Fin 4) : Nat := #[0,3,39,48][i.val]!
def modulus (h : Nat) : Nat := 100*(3*3^h+1)
def offset (i : Fin 4) (h r : Nat) : Nat :=
  coeff i + 100*(3^h*r+h+3+(if r=2 then 1 else 0))
def period (h : Fin 8) : Nat := #[60,300,60,120,60,300,420,240][h.val]!

def thirdBranch (i : Fin 4) (k h r : Nat) : Prop :=
  (i.val=0 ∧ h=0 ∧ r=2) ∨
  (i.val=2 ∧ h=0 ∧ r=2) ∨
  (i.val=1 ∧ h=1 ∧ ((k%300=183 ∧ r=1) ∨ (k%300=243 ∧ r=2))) ∨
  (i.val=3 ∧ h=1 ∧ ((k%300=108 ∧ r=1) ∨ (k%300=228 ∧ r=2)))

instance (i : Fin 4) (k h r : Nat) : Decidable (thirdBranch i k h r) := by
  unfold thirdBranch
  infer_instance

def thirdClasses (k : Nat) : Prop :=
  k%60=0 ∨ k%60=39 ∨ k%300=183 ∨ k%300=243 ∨ k%300=108 ∨ k%300=228

theorem finite_period : ∀ h : Fin 8,
    3^(period h) % modulus h.val = 1 ∧ 1 < modulus h.val ∧ period h % 60=0 := by decide

theorem positive_period : ∀ h : Fin 8, 0<period h := by decide

theorem periodic (m p k : Nat) (hm : 1<m) (hp : 3^p % m=1) :
    3^(k+4)%m=3^(k%p+4)%m := by
  have he : k+4=p*(k/p)+(k%p+4) := by
    have := Nat.mod_add_div k p
    omega
  conv => lhs; rw [he,Nat.pow_add,Nat.pow_mul,Nat.mul_mod]
  rw [Nat.pow_mod,hp, Nat.one_pow, Nat.mod_eq_of_lt hm, Nat.one_mul, Nat.mod_mod]

theorem finite_rows : ∀ (h : Fin 8) (i : Fin 4) (k : Fin (period h)) (r : Fin 2),
    k.val%60=class60 i →
    3^(k.val+4)%modulus h.val = offset i h.val (r.val+1)%modulus h.val →
    thirdBranch i k.val h.val (r.val+1) := by decide

theorem third_gate (i : Fin 4) (k h r : Nat)
    (hh : h<8) (hr : r=1 ∨ r=2) (hk : k%60=class60 i)
    (he : 3^(k+4)%modulus h = offset i h r % modulus h) :
    thirdBranch i k h r := by
  let hf : Fin 8 := ⟨h,hh⟩
  let p := period hf
  have hp0 : 0<p := positive_period hf
  let kf : Fin p := ⟨k%p,Nat.mod_lt _ hp0⟩
  let rf : Fin 2 := ⟨r-1,by omega⟩
  have hp := finite_period hf
  have h60 : k%p%60=k%60 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hp.2.2)]
  have he' : 3^(k%p+4)%modulus h = offset i h r%modulus h := by
    rw [← periodic (modulus h) p k hp.2.1 hp.1]
    exact he
  have hrow := finite_rows hf i kf rf
  have hr' : r-1+1=r := by omega
  dsimp [hf,kf,rf] at hrow
  rw [hr',← show period ⟨h,hh⟩=p from rfl, h60] at hrow
  have hg := hrow hk he'
  change thirdBranch i (k%p) h r at hg
  unfold thirdBranch at hg ⊢
  rcases hg with h0|h2|h1|h3
  · exact Or.inl h0
  · exact Or.inr (Or.inl h2)
  · have hh1 : h=1 := h1.2.1
    have hp' : p=300 := by
      subst h
      rfl
    rw [hp',Nat.mod_mod] at h1
    exact Or.inr (Or.inr (Or.inl h1))
  · have hh1 : h=1 := h3.2.1
    have hp' : p=300 := by
      subst h
      rfl
    rw [hp',Nat.mod_mod] at h3
    exact Or.inr (Or.inr (Or.inr h3))

end F119ThirdArithmetic
