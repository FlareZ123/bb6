import Lean

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent14AntihydraResidueBarriers

/-- Shifted zero-based Antihydra arithmetic state and credit. -/
def next (s : Nat × Int) : Nat × Int :=
  (s.1 + s.1 / 2, s.2 + (if s.1 % 2 = 0 then 2 else -1))

def run : Nat → (Nat × Int) → (Nat × Int)
  | 0, s => s
  | n+1, s => run n (next s)

theorem run_add (r n : Nat) (s : Nat × Int) :
    run (r+n) s = run n (run r s) := by
  induction r generalizing s with
  | zero => simp [run]
  | succ r ih =>
    rw [Nat.succ_add, run, run, ih]

/-- The first r branch choices are unchanged by a 2^r shift. -/
theorem run_shift (r x d : Nat) (b : Int) :
    run r (x + 2^r*d, b) =
      ((run r (x,b)).1 + 3^r*d, (run r (x,b)).2) := by
  induction r generalizing x d b with
  | zero => simp [run]
  | succ r ih =>
    have hpow : 2^(r+1)*d = 2*(2^r*d) := by
      simp [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    have hdiv : (x + 2*(2^r*d))/2 = x/2 + 2^r*d :=
      Nat.add_mul_div_left x _ (by decide)
    have hpar : (x + 2*(2^r*d))%2 = x%2 :=
      Nat.add_mul_mod_self_left x 2 _
    have hx : x + 2*(2^r*d) + (x + 2*(2^r*d))/2 =
        x+x/2 + 2^r*(3*d) := by
      rw [hdiv]
      have hmul : 2^r*(3*d) = 3*(2^r*d) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    simp only [run, next, hpow, hpar, hx]
    rw [ih (x+x/2) (3*d)]
    simp [Nat.pow_succ, Nat.mul_assoc]

/-- No prefix can gain more than two credit per round. -/
theorem run_credit_le (r : Nat) (s : Nat × Int) :
    (run r s).2 ≤ s.2 + 2*(r : Int) := by
  induction r generalizing s with
  | zero => simp [run]
  | succ r ih =>
    rw [run]
    have h := ih (next s)
    have hnext : (next s).2 ≤ s.2 + 2 := by
      simp [next]; split <;> omega
    simp only [Int.natCast_succ]
    omega

/-- A seed 1 mod 2^n supplies n consecutive odd rounds. -/
theorem run_odd (n m : Nat) (b : Int) :
    run n (1+2^n*m,b) = (1+3^n*m,b-(n : Int)) := by
  induction n generalizing m b with
  | zero => simp [run]
  | succ n ih =>
    have hpow : 2^(n+1)*m = 2*(2^n*m) := by
      simp [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    have hdiv : (1+2*(2^n*m))/2 = 2^n*m := by omega
    have hpar : (1+2*(2^n*m))%2 = 1 := by omega
    have hx : 1+2*(2^n*m)+(1+2*(2^n*m))/2 = 1+2^n*(3*m) := by
      rw [hdiv]
      have hmul : 2^n*(3*m) = 3*(2^n*m) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      omega
    simp only [run, next, hpow, hpar, hx]
    simp only [Nat.one_ne_zero, ite_false]
    rw [ih (3*m)]
    simp only [Nat.pow_succ, Nat.mul_assoc, Int.natCast_succ, Prod.mk.injEq]
    constructor
    · trivial
    · omega

/-- First components are independent of credit. -/
theorem state_irrel (n x : Nat) (b c : Int) :
    (run n (x,b)).1 = (run n (x,c)).1 := by
  induction n generalizing x b c with
  | zero => rfl
  | succ n ih =>
    simp only [run, next]
    exact ih _ _ _

/-- The unrestricted arithmetic trajectory must cross -1 before becoming
    negative, provided its initial credit is nonnegative. -/
theorem crossing (n : Nat) (s : Nat × Int) (hs : 0 ≤ s.2)
    (hneg : (run n s).2 < 0) :
    ∃ t, t ≤ n ∧ (run t s).2 = -1 := by
  induction n generalizing s with
  | zero => simp [run] at hneg; omega
  | succ n ih =>
    by_cases h : 0 ≤ (next s).2
    · obtain ⟨t,ht,hv⟩ := ih (next s) h (by simpa [run] using hneg)
      exact ⟨t+1, by omega, by simpa [run] using hv⟩
    · have h' : (next s).2 = -1 := by
        unfold next at h ⊢
        by_cases hp : s.1 % 2 = 0 <;> simp [hp] at h ⊢ <;> omega
      exact ⟨1, by omega, by simpa [run] using h'⟩

/-- Splitting off the least significant bit of an arbitrary residue. -/
theorem mod_twice (v p : Nat) (hp : 0 < p) :
    v % (2*p) = v%2 + 2*((v/2)%p) := by
  have hr := Nat.mod_lt (v/2) hp
  have hv := Nat.mod_lt v (by decide : 0 < 2)
  have hlt : v%2 + 2*((v/2)%p) < 2*p := by omega
  have hh : v = v%2 + 2*((v/2)%p) + (2*p)*((v/2)/p) := calc
    v = v%2 + 2*(v/2) := (Nat.mod_add_div v 2).symm
    _ = v%2 + 2*((v/2)%p + p*((v/2)/p)) := by
      exact congrArg (fun q => v%2 + 2*q) (Nat.mod_add_div (v/2) p).symm
    _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
  calc
    v % (2*p) = (v%2 + 2*((v/2)%p) + (2*p)*((v/2)/p)) % (2*p) :=
      congrArg (fun a => a%(2*p)) hh
    _ = (v%2 + 2*((v/2)%p)) % (2*p) := Nat.add_mul_mod_self_left _ _ _
    _ = _ := Nat.mod_eq_of_lt hlt

/-- An odd multiplier is surjective on every dyadic residue ring. The proof
    constructs the bits of d from low to high; no untrusted search is used. -/
theorem odd_multiplier_residue (c : Nat) (hc : c%2=1) (n : Nat) :
    ∀ a t : Nat, ∃ d, d < 2^n ∧ (a+c*d)%(2^n) = t%(2^n) := by
  induction n with
  | zero => intro a t; exact ⟨0, by decide, by omega⟩
  | succ n ih =>
    intro a t
    let e := if a%2=t%2 then 0 else 1
    have he : e < 2 := by dsimp [e]; split <;> omega
    have hbit : (a+c*e)%2 = t%2 := by
      dsimp [e]
      split
      · simpa
      · rw [Nat.mul_one, Nat.add_mod, hc]
        omega
    obtain ⟨d,hd,hrest⟩ := ih ((a+c*e)/2) (t/2)
    refine ⟨e+2*d, ?_, ?_⟩
    · rw [Nat.pow_succ]; omega
    · have hvalue : a+c*(e+2*d) = a+c*e+2*(c*d) := by
        simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]
      have hquot : (a+c*e+2*(c*d))/2 = (a+c*e)/2+c*d :=
        Nat.add_mul_div_left _ _ (by decide)
      have hrem : (a+c*e+2*(c*d))%2 = (a+c*e)%2 :=
        Nat.add_mul_mod_self_left _ _ _
      rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, hvalue,
        mod_twice _ _ (Nat.pow_pos (by decide)),
        mod_twice t _ (Nat.pow_pos (by decide)), hquot, hrem, hbit, hrest]

theorem pow_three_odd (r : Nat) : 3^r % 2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem two_pow_gt_one (n : Nat) (hn : 0 < n) : 1 < 2^n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.pow_succ]
    have h : 0 < 2^n := Nat.pow_pos (by decide)
    omega

/-- Quantitative fatal-cylinder theorem. Fix any arithmetic progression
    a mod M, where M = 2^r*u with u odd. At every precision n>0 there is a
    seed x in that progression, in [a+M*2^n,a+2*M*2^n), which necessarily
    reaches credit -1 by r+n rounds whenever 0≤b and b+2r<n.
    The witness x is independent of b. -/
theorem fatal_progression (a r u n : Nat) (hu : u%2=1) (hn : 0<n) :
    ∃ x : Nat,
      a+(2^r*u)*2^n ≤ x ∧ x < a+(2^r*u)*(2*2^n) ∧
      x%(2^r*u) = a%(2^r*u) ∧
      ∀ b : Int, 0≤b → b+2*(r : Int)<(n : Int) →
        ∃ t, t≤r+n ∧ (run t (x,b)).2 = -1 := by
  let M := 2^r*u
  let A := (run r (a,0)).1
  let c := 3^r*u
  have hc : c%2=1 := by
    dsimp [c]
    rw [Nat.mul_mod, pow_three_odd, hu]
  obtain ⟨d, hd, hdmod⟩ := odd_multiplier_residue c hc n A 1
  let x := a+M*(d+2^n)
  have hMp : 0<M := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hlow : a+M*2^n≤x := by
    dsimp [x]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left M (by omega)) a
  have hhigh : x<a+M*(2*2^n) := by
    dsimp [x]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) hMp) a
  have hcong : x%M = a%M := Nat.add_mul_mod_self_left _ _ _
  have hp : 1<2^n := two_pow_gt_one n hn
  have hmod : (A+c*(d+2^n))%(2^n)=1 := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_mul_mod_self_right,
      hdmod, Nat.mod_eq_of_lt hp]
  refine ⟨x,hlow,hhigh,hcong,?_⟩
  intro b hb hcredit
  have hshift := run_shift r a (u*(d+2^n)) b
  have hx : x = a+2^r*(u*(d+2^n)) := by simp [x,M,Nat.mul_assoc]
  have hstate : (run r (x,b)).1=A+c*(d+2^n) := by
    rw [hx,hshift]
    rw [state_irrel r a b 0]
    simp [A,c,Nat.mul_assoc]
  have hstateMod : (run r (x,b)).1 % (2^n) = 1 := by rw [hstate,hmod]
  let y := (run r (x,b)).1
  let z := (run r (x,b)).2
  have hy : y = 1+2^n*(y/2^n) := by
    have h := Nat.mod_add_div y (2^n)
    change y%(2^n)=1 at hstateMod
    rw [hstateMod] at h
    exact h.symm
  have hpair : run r (x,b) = (1+2^n*(y/2^n),z) :=
    Prod.ext hy rfl
  have hfinal : (run (r+n) (x,b)).2 = z-(n : Int) := by
    rw [run_add,hpair,run_odd]
  have hbound : z ≤ b+2*(r : Int) := run_credit_le r (x,b)
  have hneg : (run (r+n) (x,b)).2<0 := by rw [hfinal]; omega
  exact crossing (r+n) (x,b) hb hneg

/-- A safe set cannot fill even one residue class in this dyadic interval
    with nonnegative credit below the fatal threshold. No inductiveness
    or definability assumptions are needed for this obstruction. -/
theorem no_low_credit_fill (S : Nat → Int → Prop)
    (a r u n : Nat) (hu : u%2=1) (hn : 0<n)
    (hsafe : ∀ x b, S x b → ∀ t, (run t (x,b)).2 ≠ -1)
    (hfill : ∀ x, a+(2^r*u)*2^n ≤ x →
      x < a+(2^r*u)*(2*2^n) → x%(2^r*u) = a%(2^r*u) →
      ∃ b, S x b ∧ 0≤b ∧ b+2*(r : Int)<(n : Int)) : False := by
  obtain ⟨x, hlo, hhi, hmod, hfatal⟩ := fatal_progression a r u n hu hn
  obtain ⟨b, hb, hpos, hsmall⟩ := hfill x hlo hhi hmod
  obtain ⟨t, _, ht⟩ := hfatal b hpos hsmall
  exact hsafe x b hb t ht

#print axioms no_low_credit_fill
#print axioms run_shift
#print axioms odd_multiplier_residue
#print axioms fatal_progression

end BB6.Agent14AntihydraResidueBarriers
