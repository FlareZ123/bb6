import Branch29ParametricSignedTree
import Lean.Elab.Tactic.Omega

/-!
# Source soundness for the branch-29 parametric signed-tree checker

The checker is a finite affine-family refinement of the exact Signed429
inverse certificate. This module establishes the modular period lemmas
needed to connect every refined family to the original signed predicate.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace BB429Branch29Parametric

def uAt (f : Affine) (n : Nat) : Nat := f.uA*n + f.uB
def dAt (f : Affine) (n : Nat) : Nat := f.dA*n + f.dB

/-- The custom lcm used by the family splitter is a common multiple. -/
theorem lcmNat_left (a b : Nat) : a ∣ lcmNat a b := by
  change a ∣ a / Nat.gcd a b * b
  let g := Nat.gcd a b
  have hga : g ∣ a := by dsimp [g]; exact Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := by dsimp [g]; exact Nat.gcd_dvd_right _ _
  have hA : a = g * (a / g) := by
    have hm := Nat.mod_eq_zero_of_dvd hga
    have hd := Nat.mod_add_div a g
    omega
  have hB : b = g * (b / g) := by
    have hm := Nat.mod_eq_zero_of_dvd hgb
    have hd := Nat.mod_add_div b g
    omega
  have heq : a / g * b = a * (b / g) := by
    calc
      a / g * b = a / g * (g * (b / g)) := by exact congrArg (fun t : Nat => a / g * t) hB
      _ = (g * (a / g)) * (b / g) := by ac_rfl
      _ = a * (b / g) := by exact congrArg (fun t : Nat => t * (b / g)) hA.symm
  rw [heq]
  exact ⟨b / g, by ac_rfl⟩

theorem lcmNat_right (a b : Nat) : b ∣ lcmNat a b := by
  change b ∣ a / Nat.gcd a b * b
  exact ⟨a / Nat.gcd a b, by ac_rfl⟩

/-- Clearing a gcd denominator makes the corresponding coefficient
divisible by the modulus. -/
theorem slope_period (x m : Nat) (hm : 0 < m) :
    (x * (m / Nat.gcd x m)) % m = 0 := by
  let g := Nat.gcd x m
  have hgx : g ∣ x := by dsimp [g]; exact Nat.gcd_dvd_left _ _
  have hgm : g ∣ m := by dsimp [g]; exact Nat.gcd_dvd_right _ _
  have hx : x = g * (x / g) := by
    have hz := Nat.mod_eq_zero_of_dvd hgx
    have hd := Nat.mod_add_div x g
    omega
  have hm' : m = g * (m / g) := by
    have hz := Nat.mod_eq_zero_of_dvd hgm
    have hd := Nat.mod_add_div m g
    omega
  have heq : x * (m / g) = (x / g) * m := by
    calc
      x * (m / g) = (g * (x / g)) * (m / g) := by exact congrArg (fun t : Nat => t * (m / g)) hx
      _ = (x / g) * (g * (m / g)) := by ac_rfl
      _ = (x / g) * m := by exact congrArg (fun t : Nat => (x / g) * t) hm'.symm
  rw [heq]
  simp

theorem period_pos (f : Affine) : 0 < period f := by
  let a := 32 / Nat.gcd f.uA 32
  let b := 16 / Nat.gcd f.dA 16
  have hgu : 0 < Nat.gcd f.uA 32 := by
    have hd : Nat.gcd f.uA 32 ∣ 32 := Nat.gcd_dvd_right _ _
    by_contra hn
    have hz : Nat.gcd f.uA 32 = 0 := by omega
    rw [hz] at hd
    simp at hd
  have hgd : 0 < Nat.gcd f.dA 16 := by
    have hd : Nat.gcd f.dA 16 ∣ 16 := Nat.gcd_dvd_right _ _
    by_contra hn
    have hz : Nat.gcd f.dA 16 = 0 := by omega
    rw [hz] at hd
    norm_num at hd
  have ha : 0 < a := by
    dsimp [a]
    exact Nat.div_pos hgu (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _))
  have hb : 0 < b := by
    dsimp [b]
    exact Nat.div_pos hgd (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _))
  have hgab : 0 < Nat.gcd a b := by
    have hd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left _ _
    by_contra hn
    have hz : Nat.gcd a b = 0 := by omega
    rw [hz] at hd
    simp at hd
  have hg : Nat.gcd a b ≤ a :=
    Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
  have hq : 0 < a / Nat.gcd a b := Nat.div_pos hgab hg
  change 0 < a / Nat.gcd a b * b
  exact Nat.mul_pos hq hb

/-- Every refined parameter family has a 32-periodic first coefficient. -/
theorem period_u_mod (f : Affine) :
    (f.uA * period f) % 32 = 0 := by
  let pu := 32 / Nat.gcd f.uA 32
  let pd := 16 / Nat.gcd f.dA 16
  have hdiv : pu ∣ period f := by
    unfold period
    change pu ∣ lcmNat pu pd
    exact lcmNat_left pu pd
  have hbase : (f.uA * pu) % 32 = 0 := by
    exact slope_period f.uA 32 (by decide)
  obtain ⟨k, hk⟩ := hdiv
  rw [hk]
  calc
    (f.uA * (pu*k)) % 32 = ((f.uA*pu)*k) % 32 := by rw [← Nat.mul_assoc]
    _ = (((f.uA*pu)%32)*(k%32)) % 32 := by rw [Nat.mul_mod]
    _ = 0 := by simp [hbase]

/-- Every refined parameter family has a 16-periodic drift coefficient. -/
theorem period_d_mod (f : Affine) :
    (f.dA * period f) % 16 = 0 := by
  let pu := 32 / Nat.gcd f.uA 32
  let pd := 16 / Nat.gcd f.dA 16
  have hdiv : pd ∣ period f := by
    unfold period
    change pd ∣ lcmNat pu pd
    exact lcmNat_right pu pd
  have hbase : (f.dA * pd) % 16 = 0 := by
    exact slope_period f.dA 16 (by decide)
  obtain ⟨k, hk⟩ := hdiv
  rw [hk]
  calc
    (f.dA * (pd*k)) % 16 = ((f.dA*pd)*k) % 16 := by rw [← Nat.mul_assoc]
    _ = (((f.dA*pd)%16)*(k%16)) % 16 := by rw [Nat.mul_mod]
    _ = 0 := by simp [hbase]

/-- The signed Bad predicate is invariant under the exact precision
available in the affine refinement: 32 in u and 16 in D. -/
theorem bad_shift16 {a b A B : Int}
    (hA : A % 32 = 0) (hB : B % 16 = 0) :
    Signed429.bad (A+a) (B+b) ↔ Signed429.bad a b := by
  have ha2 : (A+a)%2=a%2 := by omega
  have ha8 : (A+a)%8=a%8 := by omega
  have ha16 : (A+a)%16=a%16 := by omega
  have ha32 : (A+a)%32=a%32 := by omega
  have hb4 : (B+b)%4=b%4 := by omega
  have hb8 : (B+b)%8=b%8 := by omega
  have hb16 : (B+b)%16=b%16 := by omega
  have hall : Signed429.allowed (A+a) (B+b) ↔ Signed429.allowed a b := by
    unfold Signed429.allowed
    simp [ha8, hb4]
  unfold Signed429.bad
  simp [hall, ha2, ha8, ha16, ha32, hb8, hb16]

/-- The same invariance in the natural affine coordinates (u,D). -/
theorem bad_shiftNat (u d A B : Nat)
    (hA : A % 32 = 0) (hB : B % 16 = 0) :
    Signed429.bad (rawA (u+A)) (rawB (u+A) (d+B)) ↔
    Signed429.bad (rawA u) (rawB u d) := by
  have hAi : (-(A:Int)) % 32 = 0 := by omega
  have hBi : (-(4*(A:Int)+(B:Int))) % 16 = 0 := by omega
  have hcoordA : rawA (u+A) = (-(A:Int)) + rawA u := by
    simp [rawA, Int.natCast_add]
    omega
  have hcoordB : rawB (u+A) (d+B) =
      (-(4*(A:Int)+(B:Int))) + rawB u d := by
    simp [rawB, Int.natCast_add]
    omega
  rw [hcoordA, hcoordB]
  exact bad_shift16 hAi hBi

/-- The exact signed certificate is monotone in its depth. -/
theorem signedCert_mono (d : Nat) (a b : Int)
    (h : Signed429.signedCert d a b = true) :
    Signed429.signedCert (d+1) a b = true := by
  induction d generalizing a b with
  | zero =>
      have hb : Signed429.bad a b := of_decide_eq_true (by
        simpa [Signed429.signedCert] using h)
      simp [Signed429.signedCert, hb]
  | succ d ih =>
      by_cases hb : Signed429.bad a b
      · simp [Signed429.signedCert, hb]
      · by_cases ho : a % 2 = 1
        · by_cases hs : b % 4 = 2
          · change (if Signed429.bad a b then true else
                if a % 2 = 1 then
                  Signed429.signedCert (d+1) ((a-3)/2) (b+a) &&
                    (if b % 4 = 2 then Signed429.signedCert (d+1) ((4*a+b-26)/4) ((b+4)/2) else true)
                else if b % 4 = 2 then Signed429.signedCert (d+1) ((4*a+b-14)/4) (b/2) else true) = true
            simp [hb, ho, hs]
            change (Signed429.signedCert d ((a-3)/2) (b+a) &&
                Signed429.signedCert d ((4*a+b-26)/4) ((b+4)/2)) = true at h
            exact Bool.and_eq_true_iff.mpr ⟨ih _ _ (Bool.and_eq_true_iff.mp h).1,
              ih _ _ (Bool.and_eq_true_iff.mp h).2⟩
          · change (if Signed429.bad a b then true else
                if a % 2 = 1 then
                  Signed429.signedCert (d+1) ((a-3)/2) (b+a) &&
                    (if b % 4 = 2 then Signed429.signedCert (d+1) ((4*a+b-26)/4) ((b+4)/2) else true)
                else if b % 4 = 2 then Signed429.signedCert (d+1) ((4*a+b-14)/4) (b/2) else true) = true
            simp [hb, ho, hs]
            change Signed429.signedCert d ((a-3)/2) (b+a) = true at h
            exact ih _ _ h
        · by_cases hs : b % 4 = 2
          · change (if Signed429.bad a b then true else
                if a % 2 = 1 then
                  Signed429.signedCert (d+1) ((a-3)/2) (b+a) &&
                    (if b % 4 = 2 then Signed429.signedCert (d+1) ((4*a+b-26)/4) ((b+4)/2) else true)
                else if b % 4 = 2 then Signed429.signedCert (d+1) ((4*a+b-14)/4) (b/2) else true) = true
            simp [hb, ho, hs]
            change Signed429.signedCert d ((4*a+b-14)/4) (b/2) = true at h
            exact ih _ _ h
          · simp [Signed429.signedCert, hb, ho, hs]
#print axioms lcmNat_left
#print axioms slope_period
#print axioms period_pos
#print axioms period_u_mod
#print axioms period_d_mod
#print axioms bad_shift16
#print axioms signedCert_mono

end BB429Branch29Parametric


namespace BB429Branch29Parametric

/-- Evaluating a refined affine family is the same as substituting the
Euclidean quotient and remainder of its parameter. -/
theorem uAt_refine (f : Affine) (p r q : Nat) :
    uAt (refine f p r) q = uAt f (p*q+r) := by
  unfold uAt refine
  calc
    (f.uA*p)*q + (f.uA*r+f.uB)
        = f.uA*(p*q) + (f.uA*r+f.uB) := by rw [Nat.mul_assoc]
    _ = f.uA*(p*q+r)+f.uB := by
      rw [Nat.mul_add]
      ac_rfl

theorem dAt_refine (f : Affine) (p r q : Nat) :
    dAt (refine f p r) q = dAt f (p*q+r) := by
  unfold dAt refine
  calc
    (f.dA*p)*q + (f.dA*r+f.dB)
        = f.dA*(p*q) + (f.dA*r+f.dB) := by rw [Nat.mul_assoc]
    _ = f.dA*(p*q+r)+f.dB := by
      rw [Nat.mul_add]
      ac_rfl

/-- Unfolding the executable checker exposes, for every residue class,
either a Bad leaf or a safe nonempty list of recursively certified blocks. -/
theorem familyCert_spec (fuel : Nat) (f : Affine)
    (h : familyCert (fuel+1) f = true) :
    ∀ r ∈ List.range (period f),
      let g := refine f (period f) r
      bad g.uB g.dB = true ∨
      (bad g.uB g.dB = false ∧ safeFamily g = true ∧
        children g ≠ [] ∧
        ∀ c ∈ children g, familyCert fuel c = true) := by
  simpa [familyCert] using h


/-- The F-family is the exact affine image of one raw F edge. -/
theorem fChild_at (g : Affine) (q : Nat)
    (hA : g.uA % 2 = 0) (hB : g.uB % 2 = 0) :
    uAt (fChild g) q = uAt g q / 2 ∧
    dAt (fChild g) q = dAt g q + 3*uAt g q + 3 := by
  have hAdiv : g.uA = 2*(g.uA/2) := by
    have h := Nat.mod_add_div g.uA 2
    omega
  have hBdiv : g.uB = 2*(g.uB/2) := by
    have h := Nat.mod_add_div g.uB 2
    omega
  have hsum : g.uA*q+g.uB =
      2*((g.uA/2)*q+g.uB/2) := by
    rw [hAdiv, hBdiv]
    omega
  constructor
  · unfold uAt fChild
    omega
  · unfold dAt uAt fChild
    omega

/-- The EF-family is the exact affine image of raw E followed by F. -/
theorem efChild_at (g : Affine) (q : Nat)
    (hDA : g.dA % 16 = 0) (hDB : g.dB % 8 = 0) :
    uAt (efChild g) q = uAt g q + (dAt g q + 8)/8 ∧
    dAt (efChild g) q = dAt g q / 4 + 4 := by
  have hDA8 : g.dA % 8 = 0 := by omega
  have hDB4 : g.dB % 4 = 0 := by omega
  have hDAdiv8 : g.dA = 8*(g.dA/8) := by
    have h := Nat.mod_add_div g.dA 8
    omega
  have hDBplusdiv8 : g.dB+8 = 8*((g.dB+8)/8) := by
    have h := Nat.mod_add_div (g.dB+8) 8
    omega
  have hD8 : (dAt g q+8) % 8 = 0 := by
    simp [dAt, Nat.add_mod, Nat.mul_mod, hDA8, hDB]
  have hDdiv8 : dAt g q+8 = 8*((dAt g q+8)/8) := by
    have h := Nat.mod_add_div (dAt g q+8) 8
    omega
  have hDAdiv4 : g.dA = 4*(g.dA/4) := by
    have h := Nat.mod_add_div g.dA 4
    omega
  have hDBdiv4 : g.dB = 4*(g.dB/4) := by
    have h := Nat.mod_add_div g.dB 4
    omega
  have hD4 : dAt g q % 4 = 0 := by
    simp [dAt, Nat.add_mod, Nat.mul_mod, hDAdiv4, hDBdiv4]
  have hDdiv4 : dAt g q = 4*(dAt g q/4) := by
    have h := Nat.mod_add_div (dAt g q) 4
    omega
  constructor
  · unfold uAt dAt efChild
    omega
  · unfold dAt efChild
    omega

/-- The SF-family is the exact affine image of raw S followed by F. -/
theorem sfChild_at (g : Affine) (q : Nat)
    (hDA : g.dA % 16 = 0) (hDB : g.dB % 8 = 4) :
    uAt (sfChild g) q = uAt g q + (dAt g q + 20)/8 ∧
    dAt (sfChild g) q = dAt g q / 4 - 1 := by
  have hDA8 : g.dA % 8 = 0 := by omega
  have hDB4 : g.dB % 4 = 0 := by omega
  have hDAdiv8 : g.dA = 8*(g.dA/8) := by
    have h := Nat.mod_add_div g.dA 8
    omega
  have hDBplusdiv8 : g.dB+20 = 8*((g.dB+20)/8) := by
    have h := Nat.mod_add_div (g.dB+20) 8
    omega
  have hD8 : (dAt g q+20) % 8 = 0 := by
    simp [dAt, Nat.add_mod, Nat.mul_mod, hDA8, hDB]
  have hDdiv8 : dAt g q+20 = 8*((dAt g q+20)/8) := by
    have h := Nat.mod_add_div (dAt g q+20) 8
    omega
  have hDAdiv4 : g.dA = 4*(g.dA/4) := by
    have h := Nat.mod_add_div g.dA 4
    omega
  have hDBdiv4 : g.dB = 4*(g.dB/4) := by
    have h := Nat.mod_add_div g.dB 4
    omega
  have hD4 : dAt g q % 4 = 0 := by
    simp [dAt, Nat.add_mod, Nat.mul_mod, hDAdiv4, hDBdiv4]
  have hDdiv4 : dAt g q = 4*(dAt g q/4) := by
    have h := Nat.mod_add_div (dAt g q) 4
    omega
  have hDBge : 4 ≤ g.dB := by omega
  have hDge : 4 ≤ dAt g q := by omega
  constructor
  · unfold uAt dAt sfChild
    omega
  · unfold dAt sfChild
    omega

end BB429Branch29Parametric
