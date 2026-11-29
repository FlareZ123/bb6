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
    by_cases hz : Nat.gcd f.uA 32 = 0
    · rw [hz] at hd
      simp at hd
    · omega
  have hgd : 0 < Nat.gcd f.dA 16 := by
    have hd : Nat.gcd f.dA 16 ∣ 16 := Nat.gcd_dvd_right _ _
    by_cases hz : Nat.gcd f.dA 16 = 0
    · rw [hz] at hd
      simp at hd
    · omega
  have ha : 0 < a := by
    dsimp [a]
    exact Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) hgu
  have hb : 0 < b := by
    dsimp [b]
    exact Nat.div_pos (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) hgd
  have hgab : 0 < Nat.gcd a b := by
    have hd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left _ _
    by_cases hz : Nat.gcd a b = 0
    · rw [hz] at hd
      simp at hd
      omega
    · omega
  have hg : Nat.gcd a b ≤ a :=
    Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
  have hq : 0 < a / Nat.gcd a b := Nat.div_pos hg hgab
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

#print axioms lcmNat_left
#print axioms slope_period
#print axioms period_pos
#print axioms period_u_mod
#print axioms period_d_mod
#print axioms bad_shift16



/-- A Bad signed state is closed at every finite depth. -/
theorem closed_bad (d : Nat) (a b : Int) (hbad : Signed429.bad a b) :
    Signed429.Closed d a b := by
  cases d with
  | zero =>
      rw [Signed429.Closed.eq_1]
      exact hbad
  | succ d =>
      rw [Signed429.Closed.eq_2]
      exact Or.inl hbad

/-- Signed closure is monotone in its depth. -/
theorem closed_mono (d : Nat) (a b : Int)
    (h : Signed429.Closed d a b) : Signed429.Closed (d+1) a b := by
  cases d with
  | zero =>
      rw [Signed429.Closed.eq_1] at h
      rw [Signed429.Closed.eq_2]
      exact Or.inl h
  | succ d =>
      rw [Signed429.Closed.eq_2] at h
      rw [Signed429.Closed.eq_2]
      rcases h with hb | hall
      · exact Or.inl hb
      · exact Or.inr (fun x y hr => closed_mono d x y (hall x y hr))

/-- A non-Bad state with only its forced F successor inherits closure
from that successor. -/
theorem closed_forcedF (d : Nat) (a b : Int)
    (ha : a % 2 = 1) (hb : b % 4 ≠ 2)
    (hF : Signed429.Closed d ((a-3)/2) (b+a)) :
    Signed429.Closed (d+1) a b := by
  rw [Signed429.Closed.eq_2]
  right
  intro x y hraw
  cases hraw with
  | f hbad hpar hmul hy =>
      have hx : x = (a-3)/2 := by omega
      simpa [hx, hy] using hF
  | e hbad hpar hmod hmul hy => omega
  | s hbad hpar hmod hmul hy => omega

/-- The first raw S successor is Bad when D is 0 modulo 8. -/
theorem rawS_bad_of_even_zero (u d : Nat)
    (hu : u % 2 = 0) (hd : d % 8 = 0) :
    Signed429.bad (rawS (rawA u) (rawB u d)).1
      (rawS (rawA u) (rawB u d)).2 := by
  have ha : (rawS (rawA u) (rawB u d)).1 % 2 = 0 := by
    simp [rawS, rawA, rawB]
    omega
  have hb : (rawS (rawA u) (rawB u d)).2 % 8 ≠ 2 := by
    simp [rawS, rawA, rawB]
    omega
  exact Or.inr (Or.inl ⟨ha,hb⟩)

/-- The first raw E successor is Bad when u is odd and D is 4 modulo 8. -/
theorem rawE_bad_of_odd_four (u d : Nat)
    (hu : u % 2 = 1) (hd : d % 8 = 4) :
    Signed429.bad (rawE (rawA u) (rawB u d)).1
      (rawE (rawA u) (rawB u d)).2 := by
  have ha : (rawE (rawA u) (rawB u d)).1 % 2 = 0 := by
    simp [rawE, rawA, rawB]
    omega
  have hb : (rawE (rawA u) (rawB u d)).2 % 8 ≠ 2 := by
    simp [rawE, rawA, rawB]
    omega
  exact Or.inr (Or.inl ⟨ha,hb⟩)

/-- A retained raw E successor has only its forced F continuation. -/
theorem rawE_forcedF_of_odd_zero (u d : Nat)
    (hu : u % 2 = 1) (hd : d % 8 = 0) :
    (rawE (rawA u) (rawB u d)).1 % 2 = 1 ∧
    (rawE (rawA u) (rawB u d)).2 % 4 ≠ 2 := by
  constructor <;> simp [rawE, rawA, rawB] <;> omega

/-- A retained raw S successor has only its forced F continuation. -/
theorem rawS_forcedF_of_even_four (u d : Nat)
    (hu : u % 2 = 0) (hd : d % 8 = 4) :
    (rawS (rawA u) (rawB u d)).1 % 2 = 1 ∧
    (rawS (rawA u) (rawB u d)).2 % 4 ≠ 2 := by
  constructor <;> simp [rawS, rawA, rawB] <;> omega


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
  have hall : ∀ r ∈ List.range (period f),
      let g := refine f (period f) r
      bad g.uB g.dB = true ∨
        (safeFamily g = true ∧ children g ≠ [] ∧
          ∀ c ∈ children g, familyCert fuel c = true) := by
    simpa [familyCert] using h
  intro r hr
  let g := refine f (period f) r
  have hpoint := hall r hr
  by_cases hb : bad g.uB g.dB = true
  · exact Or.inl hb
  · have hbFalse : bad g.uB g.dB = false := by
      cases hval : bad g.uB g.dB <;> simp_all
    rcases hpoint with htrue | hrest
    · exact False.elim (hb htrue)
    · exact Or.inr ⟨hbFalse, hrest.1, hrest.2.1, hrest.2.2⟩

/-- If x and y are divisible by m, division distributes over their sum. -/
theorem div_add_of_mod_zero (x y m : Nat) (hm : 0 < m)
    (hx : x % m = 0) (hy : y % m = 0) :
    (x+y)/m = x/m + y/m := by
  have hxEq : x = m*(x/m) := by
    have h := Nat.mod_add_div x m
    simpa [hx] using h.symm
  have hyEq : y = m*(y/m) := by
    have h := Nat.mod_add_div y m
    simpa [hy] using h.symm
  have hsum : x+y = m*(x/m+y/m) := by
    calc
      x+y = m*(x/m)+y := congrArg (fun z => z+y) hxEq
      _ = m*(x/m)+m*(y/m) :=
        congrArg (fun z => m*(x/m)+z) hyEq
      _ = m*(x/m+y/m) := by rw [Nat.mul_add]
  rw [hsum]
  exact Nat.mul_div_cancel_left _ hm

/-- If x is divisible by m, division distributes over its product. -/
theorem div_mul_of_mod_zero (x y m : Nat) (hm : 0 < m)
    (hx : x % m = 0) :
    (x*y)/m = (x/m)*y := by
  have hxEq : x = m*(x/m) := by
    have h := Nat.mod_add_div x m
    simpa [hx] using h.symm
  have hprod : x*y = m*((x/m)*y) := by
    calc
      x*y = (m*(x/m))*y := congrArg (fun z => z*y) hxEq
      _ = m*((x/m)*y) := by ac_rfl
  rw [hprod]
  exact Nat.mul_div_cancel_left _ hm

/-- The F-family is the exact affine image of one raw F edge. -/
theorem fChild_at (g : Affine) (q : Nat)
    (hA : g.uA % 2 = 0) (hB : g.uB % 2 = 0) :
    uAt (fChild g) q = uAt g q / 2 ∧
    dAt (fChild g) q = dAt g q + 3*uAt g q + 3 := by
  have hAq : (g.uA*q)%2=0 := by
    rw [Nat.mul_mod]
    simp [hA]
  have hdiv : (g.uA*q+g.uB)/2 = (g.uA/2)*q+g.uB/2 := by
    calc
      (g.uA*q+g.uB)/2 = (g.uA*q)/2+g.uB/2 :=
        div_add_of_mod_zero _ _ 2 (by decide : 0 < 2) hAq hB
      _ = (g.uA/2)*q+g.uB/2 := by
        rw [div_mul_of_mod_zero _ _ 2 (by decide : 0 < 2) hA]
  constructor
  · simpa [uAt,fChild] using hdiv.symm
  · simp [dAt,uAt,fChild,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] <;> omega

/-- The EF-family is the exact affine image of raw E followed by F. -/
theorem efChild_at (g : Affine) (q : Nat)
    (hDA : g.dA % 16 = 0) (hDB : g.dB % 8 = 0) :
    uAt (efChild g) q = uAt g q + (dAt g q + 8)/8 ∧
    dAt (efChild g) q = dAt g q / 4 + 4 := by
  have hDA8 : g.dA%8=0 := by omega
  have hDA4 : g.dA%4=0 := by omega
  have hDB4 : g.dB%4=0 := by omega
  have hDAq8 : (g.dA*q)%8=0 := by rw [Nat.mul_mod]; simp [hDA8]
  have hDAq4 : (g.dA*q)%4=0 := by rw [Nat.mul_mod]; simp [hDA4]
  have hDBplus8 : (g.dB+8)%8=0 := by omega
  have hsumDiv8 :
      (g.dA*q+g.dB+8)/8 = (g.dA/8)*q+(g.dB+8)/8 := by
    calc
      (g.dA*q+g.dB+8)/8
          = (g.dA*q)/8+(g.dB+8)/8 :=
            div_add_of_mod_zero _ _ 8 (by decide : 0 < 8) hDAq8 hDBplus8
      _ = (g.dA/8)*q+(g.dB+8)/8 :=
            by rw [div_mul_of_mod_zero _ _ 8 (by decide : 0 < 8) hDA8]
  have hsumDiv4 :
      (g.dA*q+g.dB)/4 = (g.dA/4)*q+g.dB/4 := by
    calc
      (g.dA*q+g.dB)/4
          = (g.dA*q)/4+g.dB/4 :=
            div_add_of_mod_zero _ _ 4 (by decide : 0 < 4) hDAq4 hDB4
      _ = (g.dA/4)*q+g.dB/4 :=
            by rw [div_mul_of_mod_zero _ _ 4 (by decide : 0 < 4) hDA4]
  constructor
  · unfold uAt dAt efChild
    simp only [Nat.add_mul]
    rw [hsumDiv8]
    omega
  · unfold dAt efChild
    rw [hsumDiv4]
    omega

/-- The SF-family is the exact affine image of raw S followed by F. -/
theorem sfChild_at (g : Affine) (q : Nat)
    (hDA : g.dA % 16 = 0) (hDB : g.dB % 8 = 4) :
    uAt (sfChild g) q = uAt g q + (dAt g q + 20)/8 ∧
    dAt (sfChild g) q = dAt g q / 4 - 1 := by
  have hDA8 : g.dA%8=0 := by omega
  have hDA4 : g.dA%4=0 := by omega
  have hDB4 : g.dB%4=0 := by omega
  have hDAq8 : (g.dA*q)%8=0 := by rw [Nat.mul_mod]; simp [hDA8]
  have hDAq4 : (g.dA*q)%4=0 := by rw [Nat.mul_mod]; simp [hDA4]
  have hDBplus20 : (g.dB+20)%8=0 := by omega
  have hsumDiv8 :
      (g.dA*q+g.dB+20)/8 = (g.dA/8)*q+(g.dB+20)/8 := by
    calc
      (g.dA*q+g.dB+20)/8
          = (g.dA*q)/8+(g.dB+20)/8 :=
            div_add_of_mod_zero _ _ _ (by decide) hDAq8 hDBplus20
      _ = (g.dA/8)*q+(g.dB+20)/8 :=
            by rw [div_mul_of_mod_zero _ _ 8 (by decide : 0 < 8) hDA8]
  have hsumDiv4 :
      (g.dA*q+g.dB)/4 = (g.dA/4)*q+g.dB/4 := by
    calc
      (g.dA*q+g.dB)/4
          = (g.dA*q)/4+g.dB/4 :=
            div_add_of_mod_zero _ _ 4 (by decide : 0 < 4) hDAq4 hDB4
      _ = (g.dA/4)*q+g.dB/4 :=
            by rw [div_mul_of_mod_zero _ _ 4 (by decide : 0 < 4) hDA4]
  have hDBge : 1 ≤ g.dB/4 := by omega
  constructor
  · unfold uAt dAt sfChild
    simp only [Nat.add_mul]
    rw [hsumDiv8]
    omega
  · unfold dAt sfChild
    rw [hsumDiv4]
    omega


/-- The F endpoint of an affine family is exactly its fChild family. -/
theorem fChild_raw_eq (g : Affine) (q : Nat)
    (hUA : g.uA % 32 = 0) (hUB : g.uB % 2 = 0) :
    rawF (rawA (uAt g q)) (rawB (uAt g q) (dAt g q)) =
      (rawA (uAt (fChild g) q), rawB (uAt (fChild g) q) (dAt (fChild g) q)) := by
  have hUA2 : g.uA%2=0 := by omega
  have hu : uAt g q % 2 = 0 := by
    simp [uAt, Nat.add_mod, Nat.mul_mod, hUA2, hUB]
  have hcoords := fChild_at g q hUA2 hUB
  have hblock := blockF_raw (uAt g q) (dAt g q) hu
  rw [← hcoords.1, ← hcoords.2] at hblock
  exact hblock

/-- The EF endpoint is exactly its affine efChild family. -/
theorem efChild_raw_eq (g : Affine) (q : Nat)
    (hUA : g.uA % 32 = 0) (hDA : g.dA % 16 = 0)
    (hDB : g.dB % 8 = 0) (hUB : g.uB % 2 = 1) :
    rawF (rawE (rawA (uAt g q)) (rawB (uAt g q) (dAt g q))).1
      (rawE (rawA (uAt g q)) (rawB (uAt g q) (dAt g q))).2 =
      (rawA (uAt (efChild g) q), rawB (uAt (efChild g) q) (dAt (efChild g) q)) := by
  have hUA2 : g.uA%2=0 := by omega
  have hu : uAt g q%2=1 := by
    simp [uAt, Nat.add_mod, Nat.mul_mod, hUA2, hUB]
  have hdA8 : g.dA%8=0 := by omega
  have hd : dAt g q%8=0 := by
    simp [dAt, Nat.add_mod, Nat.mul_mod, hdA8, hDB]
  have hcoords := efChild_at g q hDA hDB
  have hblock := blockEF_raw (uAt g q) (dAt g q) hu hd
  rw [← hcoords.1, ← hcoords.2] at hblock
  exact hblock

/-- The SF endpoint is exactly its affine sfChild family. -/
theorem sfChild_raw_eq (g : Affine) (q : Nat)
    (hUA : g.uA % 32 = 0) (hDA : g.dA % 16 = 0)
    (hDB : g.dB % 8 = 4) (hUB : g.uB % 2 = 0) :
    rawF (rawS (rawA (uAt g q)) (rawB (uAt g q) (dAt g q))).1
      (rawS (rawA (uAt g q)) (rawB (uAt g q) (dAt g q))).2 =
      (rawA (uAt (sfChild g) q), rawB (uAt (sfChild g) q) (dAt (sfChild g) q)) := by
  have hUA2 : g.uA%2=0 := by omega
  have hu : uAt g q%2=0 := by
    simp [uAt, Nat.add_mod, Nat.mul_mod, hUA2, hUB]
  have hdA8 : g.dA%8=0 := by omega
  have hd : dAt g q%8=4 := by
    simp [dAt, Nat.add_mod, Nat.mul_mod, hdA8, hDB]
  have hcoords := sfChild_at g q hDA hDB
  have hblock := blockSF_raw (uAt g q) (dAt g q) hu hd
  rw [← hcoords.1, ← hcoords.2] at hblock
  exact hblock

end BB429Branch29Parametric


namespace BB429Branch29Parametric

/-- Every all-parameter affine-family certificate gives a closed exact
Signed429 inverse tree.  One block consumes one raw F edge, or two raw
E/S-then-F edges; the omitted raw S (D=0 mod 8) and E (D=4 mod 8)
branches are immediate Bad states. -/
theorem familyCert_closed :
    ∀ fuel f, familyCert fuel f = true →
      ∀ q, Signed429.Closed (2*fuel)
        (rawA (uAt f q)) (rawB (uAt f q) (dAt f q)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro f h q
      simp [familyCert] at h
  | succ fuel ih =>
      intro f h q
      let p := period f
      let r := q % p
      let Q := q / p
      let g := refine f p r
      have hp : 0 < p := by
        dsimp [p]
        exact period_pos f
      have hqr : q = p*Q+r := by
        dsimp [Q,r]
        have hm := Nat.mod_add_div q p
        calc
          q = q%p + p*(q/p) := hm.symm
          _ = p*(q/p) + q%p := by ac_rfl
      have hr : r ∈ List.range (period f) := by
        dsimp [r]
        exact List.mem_range.mpr (Nat.mod_lt q hp)
      have hspec := familyCert_spec fuel f h r hr
      have hUA : g.uA % 32 = 0 := by
        dsimp [g,refine,p]
        exact period_u_mod f
      have hDA : g.dA % 16 = 0 := by
        dsimp [g,refine,p]
        exact period_d_mod f
      have hUA2 : g.uA % 2 = 0 := by omega
      have hDA8 : g.dA % 8 = 0 := by omega
      have huEq : uAt g Q = uAt f q := by
        rw [uAt_refine]
        exact congrArg (uAt f) hqr.symm
      have hdEq : dAt g Q = dAt f q := by
        rw [dAt_refine]
        exact congrArg (dAt f) hqr.symm
      have hAshift : (g.uA*Q) % 32 = 0 := by
        rw [Nat.mul_mod]
        simp [hUA]
      have hDshift : (g.dA*Q) % 16 = 0 := by
        rw [Nat.mul_mod]
        simp [hDA]
      rcases hspec with hbad | ⟨hbadFalse, hsafe, hnonempty, hchild⟩
      · have hb0 : Signed429.bad (rawA g.uB) (rawB g.uB g.dB) := by
          simpa [bad,rawA,rawB] using (of_decide_eq_true hbad)
        have hbq : Signed429.bad (rawA (uAt g Q))
            (rawB (uAt g Q) (dAt g Q)) := by
          have hs := bad_shiftNat g.uB g.dB (g.uA*Q) (g.dA*Q)
            hAshift hDshift
          simpa [uAt,dAt,Nat.add_comm] using hs.mpr hb0
        have hc := closed_bad (2*(fuel+1)) _ _ hbq
        simpa [Nat.mul_add,huEq,hdEq] using hc
      · let u := uAt g Q
        let d := dAt g Q
        have huParity : g.uB % 2 = u % 2 := by
          dsimp [u,uAt]
          simp [Nat.add_mod,Nat.mul_mod,hUA2]
        have hdResidue : g.dB % 8 = d % 8 := by
          dsimp [d,dAt]
          simp [Nat.add_mod,Nat.mul_mod,hDA8]
        have hroot : Signed429.Closed (2*fuel+2)
            (rawA u) (rawB u d) := by
          change Signed429.Closed ((2*fuel+1)+1) (rawA u) (rawB u d)
          rw [Signed429.Closed.eq_2]
          right
          intro x y hraw
          cases hraw with
          | f hg hp' hx hy =>
              have huEven : u % 2 = 0 := by
                simp [rawA] at hp'
                omega
              have huBase : g.uB % 2 = 0 := by omega
              have hFcert : familyCert fuel (fChild g) = true := by
                apply hchild
                change fChild g ∈ children g
                simp [children,huBase]
              have hFclosed := ih (fChild g) hFcert Q
              have hFmap := fChild_raw_eq g Q hUA huBase
              have hxF : x = (rawA u-3)/2 := by omega
              have hyF : y = rawB u d + rawA u := by omega
              have hFchild : Signed429.Closed (2*fuel)
                  (rawF (rawA u) (rawB u d)).1
                  (rawF (rawA u) (rawB u d)).2 := by
                simpa [u,d,hFmap] using hFclosed
              rw [hxF,hyF]
              have hmono := closed_mono (2*fuel) _ _ hFchild
              simpa [rawF] using hmono
          | e hg hp' hm hx hy =>
              have huOdd : u % 2 = 1 := by
                simp [rawA] at hp'
                omega
              have hdDiv4 : d % 4 = 0 := by
                simp [rawB] at hm
                omega
              have hdCase : d % 8 = 0 ∨ d % 8 = 4 := by omega
              rcases hdCase with hd0 | hd4
              · have huBase : g.uB % 2 = 1 := by omega
                have hdBase : g.dB % 8 = 0 := by omega
                have hEFcert : familyCert fuel (efChild g) = true := by
                  apply hchild
                  change efChild g ∈ children g
                  simp [children,huBase,hdBase]
                have hEFclosed := ih (efChild g) hEFcert Q
                have hEFmap := efChild_raw_eq g Q hUA hDA hdBase huBase
                have hxE : x = (4*rawA u+rawB u d-14)/4 := by omega
                have hyE : y = rawB u d/2 := by omega
                have hEFchild : Signed429.Closed (2*fuel)
                    (rawF (rawE (rawA u) (rawB u d)).1
                      (rawE (rawA u) (rawB u d)).2).1
                    (rawF (rawE (rawA u) (rawB u d)).1
                      (rawE (rawA u) (rawB u d)).2).2 := by
                  simpa [u,d,hEFmap] using hEFclosed
                have hEFchild' : Signed429.Closed (2*fuel)
                    (((rawE (rawA u) (rawB u d)).1-3)/2)
                    ((rawE (rawA u) (rawB u d)).2+
                      (rawE (rawA u) (rawB u d)).1) := by
                  simpa [rawF] using hEFchild
                have hforced := rawE_forcedF_of_odd_zero u d huOdd hd0
                have hEclosed := closed_forcedF (2*fuel)
                  (rawE (rawA u) (rawB u d)).1
                  (rawE (rawA u) (rawB u d)).2
                  hforced.1 hforced.2 hEFchild'
                rw [hxE,hyE]
                simpa [rawE] using hEclosed
              · have hEbad := rawE_bad_of_odd_four u d huOdd hd4
                have hxE : x = (4*rawA u+rawB u d-14)/4 := by omega
                have hyE : y = rawB u d/2 := by omega
                have hEclosed := closed_bad (2*fuel+1)
                  (rawE (rawA u) (rawB u d)).1
                  (rawE (rawA u) (rawB u d)).2 hEbad
                rw [hxE,hyE]
                simpa [rawE] using hEclosed
          | s hg hp' hm hx hy =>
              have huEven : u % 2 = 0 := by
                simp [rawA] at hp'
                omega
              have hdDiv4 : d % 4 = 0 := by
                simp [rawB] at hm
                omega
              have hdCase : d % 8 = 0 ∨ d % 8 = 4 := by omega
              rcases hdCase with hd0 | hd4
              · have hSbad := rawS_bad_of_even_zero u d huEven hd0
                have hxS : x = (4*rawA u+rawB u d-26)/4 := by omega
                have hyS : y = (rawB u d+4)/2 := by omega
                have hSclosed := closed_bad (2*fuel+1)
                  (rawS (rawA u) (rawB u d)).1
                  (rawS (rawA u) (rawB u d)).2 hSbad
                rw [hxS,hyS]
                simpa [rawS] using hSclosed
              · have huBase : g.uB % 2 = 0 := by omega
                have hdBase : g.dB % 8 = 4 := by omega
                have hSFcert : familyCert fuel (sfChild g) = true := by
                  apply hchild
                  change sfChild g ∈ children g
                  simp [children,huBase,hdBase]
                have hSFclosed := ih (sfChild g) hSFcert Q
                have hSFmap := sfChild_raw_eq g Q hUA hDA hdBase huBase
                have hxS : x = (4*rawA u+rawB u d-26)/4 := by omega
                have hyS : y = (rawB u d+4)/2 := by omega
                have hSFchild : Signed429.Closed (2*fuel)
                    (rawF (rawS (rawA u) (rawB u d)).1
                      (rawS (rawA u) (rawB u d)).2).1
                    (rawF (rawS (rawA u) (rawB u d)).1
                      (rawS (rawA u) (rawB u d)).2).2 := by
                  simpa [u,d,hSFmap] using hSFclosed
                have hSFchild' : Signed429.Closed (2*fuel)
                    (((rawS (rawA u) (rawB u d)).1-3)/2)
                    ((rawS (rawA u) (rawB u d)).2+
                      (rawS (rawA u) (rawB u d)).1) := by
                  simpa [rawF] using hSFchild
                have hforced := rawS_forcedF_of_even_four u d huEven hd4
                have hSclosed := closed_forcedF (2*fuel)
                  (rawS (rawA u) (rawB u d)).1
                  (rawS (rawA u) (rawB u d)).2
                  hforced.1 hforced.2 hSFchild'
                rw [hxS,hyS]
                simpa [rawS] using hSclosed
        simpa [Nat.mul_add,u,d,huEq,hdEq] using hroot

end BB429Branch29Parametric
